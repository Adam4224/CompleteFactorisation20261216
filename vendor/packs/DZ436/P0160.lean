-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0158
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0156

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ThetaLocalInverse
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
# The completed theta-intertwining theorem: local injectivity of theta

The theta series has a unit linear coefficient and integral higher
coefficients.  This file records the resulting nonarchimedean local
isometry on the maximal ideal.
-/

noncomputable section

open Filter
open scoped LaurentSeries NNReal NormedField PowerSeries
  PowerSeries.WithPiTopology Topology Valued WithZero


universe u v w

namespace LubinTate
namespace EqualCharacteristic

variable {ι E : Type*}

private theorem norm_finset_sum_le_of_norm_le
    [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {f : ι → E} (t : Finset ι) {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ t, ‖f i‖ ≤ C) :
    ‖∑ i ∈ t, f i‖ ≤ C := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hC
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max (f a) (∑ i ∈ t, f i)).trans
        (max_le (hf a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- A convergent series in an ultrametric group has norm bounded by any
common bound for all its terms. -/
theorem norm_le_of_hasSum_of_norm_le
    [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {f : ι → E} {s : E} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) (hs : HasSum f s) :
    ‖s‖ ≤ C := by
  classical
  have hpartial : ∀ t : Finset ι, ‖∑ i ∈ t, f i‖ ≤ C := by
    intro t
    exact norm_finset_sum_le_of_norm_le t hC (fun i _ ↦ hf i)
  have hsClosed : s ∈ Metric.closedBall (0 : E) C :=
    Metric.isClosed_closedBall.mem_of_tendsto hs
      (Filter.Eventually.of_forall fun t ↦ by
        simpa [Metric.mem_closedBall] using hpartial t)
  simpa [Metric.mem_closedBall] using hsClosed

/-- The two-variable geometric factor in `x^n-y^n` is bounded by the
larger of `‖x‖` and `‖y‖` on the open unit ball, once `n ≥ 2`. -/
private theorem norm_geomSum₂_le_max
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (x y : Valued.integer L) (n : ℕ) (hn : 2 ≤ n)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)‖ ≤
      max ‖x‖ ‖y‖ := by
  let r : ℝ := max ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hx hy
  apply norm_finset_sum_le_of_norm_le (Finset.range n) hr0
  intro i hiMem
  have hi : i < n := Finset.mem_range.mp hiMem
  have hxi : ‖x‖ ^ i ≤ r ^ i :=
      pow_le_pow_left₀ (norm_nonneg x) (le_max_left _ _) _
  have hyi : ‖y‖ ^ (n - 1 - i) ≤ r ^ (n - 1 - i) :=
      pow_le_pow_left₀ (norm_nonneg y) (le_max_right _ _) _
  rw [norm_mul, norm_pow, norm_pow]
  calc
    ‖x‖ ^ i * ‖y‖ ^ (n - 1 - i) ≤ r ^ i * r ^ (n - 1 - i) :=
      mul_le_mul hxi hyi (pow_nonneg (norm_nonneg y) _) (pow_nonneg hr0 _)
    _ = r ^ (n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    _ = r ^ (n - 2) * r := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    _ ≤ 1 * r :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1.le) hr0
    _ = r := one_mul r

/-- Higher power differences contract strictly relative to `x-y` on the
open unit ball. -/
private theorem norm_pow_sub_pow_le_max_mul_norm_sub
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (x y : Valued.integer L) (n : ℕ) (hn : 2 ≤ n)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    ‖x ^ n - y ^ n‖ ≤ max ‖x‖ ‖y‖ * ‖x - y‖ := by
  rw [← (Commute.all x y).mul_geom_sum₂ n, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_geomSum₂_le_max x y n hn hx hy) (norm_nonneg (x - y))

/-- Nonarchimedean inverse-function estimate for an integral power series.

The coefficient sequence is valued in the valuation ring.  A unit linear
coefficient makes any two convergent evaluations on the open unit ball an
isometry.  No characteristic assumption is needed. -/
theorem integralPowerSeriesEvaluation_norm_sub
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (c : ℕ → Valued.integer L) (hc₁ : IsUnit (c 1))
    (x y fx fy : Valued.integer L)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hfx : HasSum (fun m : ℕ ↦ c m * x ^ m) fx)
    (hfy : HasSum (fun m : ℕ ↦ c m * y ^ m) fy) :
    ‖fx - fy‖ = ‖x - y‖ := by
  by_cases hxy : x = y
  · subst y
    have hvalue : fx = fy := hfx.unique hfy
    subst fy
    simp
  let term : ℕ → Valued.integer L :=
    fun m ↦ c m * x ^ m - c m * y ^ m
  let linear : Valued.integer L := c 1 * (x - y)
  let remainder : Valued.integer L := (fx - fy) - linear
  let r : ℝ := max ‖x‖ ‖y‖
  have hr0 : 0 ≤ r := le_trans (norm_nonneg x) (le_max_left _ _)
  have hr1 : r < 1 := max_lt hx hy
  have hdiff : HasSum term (fx - fy) := by
    simpa only [term] using hfx.sub hfy
  have hprefix : ∑ i ∈ Finset.range 2, term i = linear := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [term, linear]
    ring
  have htail : HasSum (fun m : ℕ ↦ term (m + 2)) remainder := by
    have h := (hasSum_nat_add_iff' (f := term) 2).2 hdiff
    rwa [hprefix] at h
  have htermBound : ∀ m : ℕ,
      ‖term (m + 2)‖ ≤ r * ‖x - y‖ := by
    intro m
    change ‖c (m + 2) * x ^ (m + 2) -
      c (m + 2) * y ^ (m + 2)‖ ≤ r * ‖x - y‖
    rw [← mul_sub, norm_mul]
    calc
      ‖c (m + 2)‖ * ‖x ^ (m + 2) - y ^ (m + 2)‖ ≤
          1 * (r * ‖x - y‖) :=
        mul_le_mul (Valued.integer.norm_le_one _) (by
          simpa only [r] using
            norm_pow_sub_pow_le_max_mul_norm_sub x y (m + 2) (by omega) hx hy)
          (norm_nonneg _) zero_le_one
      _ = r * ‖x - y‖ := one_mul _
  have hremainder_le : ‖remainder‖ ≤ r * ‖x - y‖ :=
    norm_le_of_hasSum_of_norm_le
      (mul_nonneg hr0 (norm_nonneg (x - y))) htermBound htail
  have hsubpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hremainder_lt : ‖remainder‖ < ‖x - y‖ :=
    hremainder_le.trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hr1 hsubpos)
  have hlinear : ‖linear‖ = ‖x - y‖ := by
    change ‖c 1 * (x - y)‖ = ‖x - y‖
    rw [norm_mul,
      (Valued.integer.isUnit_iff_norm_eq_one.mp hc₁), one_mul]
  have hdecomp : fx - fy = linear + remainder := by
    simp [remainder]
  rw [hdecomp]
  calc
    ‖linear + remainder‖ = max ‖linear‖ ‖remainder‖ :=
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (hlinear.trans_ne hremainder_lt.ne')
    _ = ‖x - y‖ := by
      rw [hlinear, max_eq_left hremainder_lt.le]

/-- Consequently, any analytic evaluation with integral coefficients and
unit linear coefficient is injective on the open unit ball. -/
theorem integralPowerSeriesEvaluation_injectiveOn
    {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
    (c : ℕ → Valued.integer L) (hc₁ : IsUnit (c 1))
    (eval : Valued.integer L → Valued.integer L)
    (hsum : ∀ x : Valued.integer L, ‖x‖ < 1 →
      HasSum (fun m : ℕ ↦ c m * x ^ m) (eval x)) :
    Set.InjOn eval {x | ‖x‖ < 1} := by
  intro x hx y hy hxy
  have hnorm := integralPowerSeriesEvaluation_norm_sub c hc₁ x y
    (eval x) (eval y) hx hy (hsum x hx) (hsum y hy)
  rw [hxy, sub_self, norm_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicThetaInverseLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

noncomputable local instance equalCharacteristicThetaInverseLevelIsUltrametric
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelIsUltrametric F n

noncomputable local instance equalCharacteristicThetaInverseLevelCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCompleteSpace F n

noncomputable local instance equalCharacteristicThetaInverseLevelValued
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  equalCharacteristicCompletedLevelValued F n

noncomputable local instance equalCharacteristicThetaInverseIntegerLinearTopology
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedLevelField F n))
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerLinearTopology

noncomputable local instance equalCharacteristicThetaInverseIntegerCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerCompleteSpace

noncomputable local instance equalCharacteristicThetaInverseIntegerUniformAddGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerIsUniformAddGroup

 noncomputable local instance equalCharacteristicThetaInverseCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace ((AlgebraicClosure F.residueField)⟦X⟧) := ⊥

private theorem equalCharacteristicThetaInverseCoefficientHom_continuous
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous (equalCharacteristicCompletedLevelCoefficientHom F n) :=
  continuous_of_discreteTopology

/-- Norm `< 1` supplies the analytic evaluation hypothesis for a point in
the completed-level valuation ring. -/
theorem equalCharacteristicCompletedLevel_hasEval_of_norm_lt_one
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : ‖x‖ < 1) :
    PowerSeries.HasEval x := by
  change Tendsto (fun m : ℕ ↦ x ^ m) atTop (nhds 0)
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx

/-- The linear coefficient of theta stays a unit after inclusion into any
completed level valuation ring. -/
theorem equalCharacteristicThetaCompletedCoefficientOne_isUnit
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsUnit
      (equalCharacteristicCompletedLevelCoefficientHom F n
        (PowerSeries.coeff 1 (equalCharacteristicThetaSeries u))) := by
  apply IsUnit.map (equalCharacteristicCompletedLevelCoefficientHom F n)
  rw [equalCharacteristicThetaSeries_coeff_one,
    PowerSeries.isUnit_iff_constantCoeff]
  apply isUnit_iff_ne_zero.mpr
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    (equalCharacteristicSemilinearUnit_constantCoeff_ne_zero
      (u : F.residueField⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff
          (u : F.residueField⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero))

/-- Theta evaluated at an arbitrary point of the completed-level maximal
ideal. -/
noncomputable def equalCharacteristicThetaOnCompletedLevelMaximalIdeal
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : {x : Valued.integer (equalCharacteristicCompletedLevelField F n) //
      ‖x‖ < 1}) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n x
    (equalCharacteristicCompletedLevel_hasEval_of_norm_lt_one F n x x.property)
    (equalCharacteristicThetaSeries u)

/-- States the theorem `equalCharacteristicThetaOnCompletedLevelMaximalIdeal_hasSum`. -/
theorem equalCharacteristicThetaOnCompletedLevelMaximalIdeal_hasSum
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : {x : Valued.integer (equalCharacteristicCompletedLevelField F n) //
      ‖x‖ < 1}) :
    HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m (equalCharacteristicThetaSeries u)) *
          (x : Valued.integer
            (equalCharacteristicCompletedLevelField F n)) ^ m)
      (equalCharacteristicThetaOnCompletedLevelMaximalIdeal F u n x) := by
  rw [equalCharacteristicThetaOnCompletedLevelMaximalIdeal,
    equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (equalCharacteristicThetaInverseCoefficientHom_continuous F n)
    (equalCharacteristicCompletedLevel_hasEval_of_norm_lt_one F n x x.property)
    (equalCharacteristicThetaSeries u)

/-- The faithful analytic conclusion used in the completed theta-intertwining theorem: theta is a
local isometry, hence injective, on the completed-level maximal ideal. -/
theorem equalCharacteristicThetaOnCompletedLevelMaximalIdeal_norm_sub
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x y : {x : Valued.integer (equalCharacteristicCompletedLevelField F n) //
      ‖x‖ < 1}) :
    ‖equalCharacteristicThetaOnCompletedLevelMaximalIdeal F u n x -
        equalCharacteristicThetaOnCompletedLevelMaximalIdeal F u n y‖ =
      ‖(x : Valued.integer (equalCharacteristicCompletedLevelField F n)) - y‖ := by
  exact integralPowerSeriesEvaluation_norm_sub
    (fun m : ℕ ↦
      equalCharacteristicCompletedLevelCoefficientHom F n
        (PowerSeries.coeff m (equalCharacteristicThetaSeries u)))
    (equalCharacteristicThetaCompletedCoefficientOne_isUnit F u n)
    x y
    (equalCharacteristicThetaOnCompletedLevelMaximalIdeal F u n x)
    (equalCharacteristicThetaOnCompletedLevelMaximalIdeal F u n y)
    x.property y.property
    (equalCharacteristicThetaOnCompletedLevelMaximalIdeal_hasSum F u n x)
    (equalCharacteristicThetaOnCompletedLevelMaximalIdeal_hasSum F u n y)

/-- States the theorem `equalCharacteristicThetaOnCompletedLevelMaximalIdeal_injective`. -/
theorem equalCharacteristicThetaOnCompletedLevelMaximalIdeal_injective
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Function.Injective
      (equalCharacteristicThetaOnCompletedLevelMaximalIdeal F u n) := by
  intro x y hxy
  apply Subtype.ext
  have hnorm :=
    equalCharacteristicThetaOnCompletedLevelMaximalIdeal_norm_sub F u n x y
  rw [hxy, sub_self, norm_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm.symm)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectThetaAtCompletedLevel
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
# The completed theta-intertwining theorem: direct theta at the standard completed level

The standard completed primitive point `lambda` is a division-level `n + 1`
point for the source parameter `T`.  This file genuinely evaluates the
direct theta series at `lambda`, iterates

`theta^φ ∘ e_T = e_(uT) ∘ theta`,

and proves that `theta(lambda)` is primitive target `uT`-torsion at the
same division level.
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

 instance equalCharacteristicDirectThetaCompletedBaseCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] :
    CharP (equalCharacteristicCompletedUnramifiedField F.residueField)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap F.residueField
      (equalCharacteristicCompletedUnramifiedField F.residueField)).injective
    F.residueCharacteristic

 instance equalCharacteristicDirectThetaCompletedLevelCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    CharP (equalCharacteristicCompletedLevelField F n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).injective
    F.residueCharacteristic

noncomputable local instance
    equalCharacteristicDirectThetaBaseValuationIsNontrivial
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial F.residueField

noncomputable local instance equalCharacteristicDirectThetaBaseValuationRankOne
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne F.residueField

noncomputable local instance equalCharacteristicDirectThetaBaseNormedField
    (F : LocalField.{u, v} K) :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedBaseNormedField F.residueField

noncomputable local instance equalCharacteristicDirectThetaLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

noncomputable local instance equalCharacteristicDirectThetaLevelIsUltrametric
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelIsUltrametric F n

noncomputable local instance equalCharacteristicDirectThetaLevelCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCompleteSpace F n

noncomputable local instance equalCharacteristicDirectThetaLevelValued
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  equalCharacteristicCompletedLevelValued F n

noncomputable local instance equalCharacteristicDirectThetaIntegerLinearTopology
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedLevelField F n))
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerLinearTopology

noncomputable local instance equalCharacteristicDirectThetaIntegerCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerCompleteSpace

noncomputable local instance equalCharacteristicDirectThetaIntegerUniformAddGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerIsUniformAddGroup

 noncomputable local instance
    equalCharacteristicDirectThetaCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace ((AlgebraicClosure F.residueField)⟦X⟧) := ⊥

private theorem equalCharacteristicDirectThetaCoefficientHom_continuous
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous (equalCharacteristicCompletedLevelCoefficientHom F n) :=
  continuous_of_discreteTopology

 noncomputable local instance equalCharacteristicDirectThetaCoefficientAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra ((AlgebraicClosure F.residueField)⟦X⟧)
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  (equalCharacteristicCompletedLevelCoefficientHom F n).toAlgebra

/-- The formal source `T` maps to the actual standard completed-level
uniformizer. -/
@[simp]
theorem equalCharacteristicDirectThetaSourceUniformizerInteger_coe
    (F : LocalField.{u, v} K) (n : ℕ) :
    ((equalCharacteristicCompletedLevelUniformizerInteger F n :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicCompletedLevelUniformizer F n := by
  simp [equalCharacteristicCompletedLevelUniformizerInteger,
    equalCharacteristicCompletedLevelCoefficientHom,
    equalCharacteristicCompletedBaseIntegerToLevel,
    equalCharacteristicCompletedLevelUniformizer,
    equalCharacteristicCompletedBaseUniformizer]
  exact congrArg
    (algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n))
    (PowerSeries.coe_X (R := AlgebraicClosure F.residueField))

/-- The direct target parameter `uT` in the standard completed-level
valuation ring. -/
noncomputable def equalCharacteristicDirectThetaTargetUniformizerInteger
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCoefficientHom F n
    (equalCharacteristicDirectCompletedTargetUniformizer u)

/-- The same genuine target parameter in the ambient completed level field. -/
noncomputable def equalCharacteristicDirectThetaTargetUniformizer
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedLevelField F n :=
  (equalCharacteristicDirectThetaTargetUniformizerInteger F u n :
    equalCharacteristicCompletedLevelField F n)

/-- Coercing the integral theta target uniformizer returns its field value. -/
@[simp]
theorem equalCharacteristicDirectThetaTargetUniformizerInteger_coe
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ((equalCharacteristicDirectThetaTargetUniformizerInteger F u n :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicDirectThetaTargetUniformizer F u n :=
  rfl

/-- The standard source orbit of the chosen primitive point. -/
noncomputable def equalCharacteristicDirectThetaSourceIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    equalCharacteristicCompletedLevelField F n :=
  equalCharacteristicLubinTateAmbientPiIterate F
    (equalCharacteristicCompletedLevelUniformizer F n) i
    (equalCharacteristicCompletedPrimitiveRoot F n)

private theorem equalCharacteristicDirectTheta_sourceIterate_norm_lt_one_aux
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ)
    (x : equalCharacteristicCompletedLevelField F n) (hx : ‖x‖ < 1) :
    ‖equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicCompletedLevelUniformizer F n) i x‖ < 1 := by
  induction i generalizing x with
  | zero =>
      rw [equalCharacteristicLubinTateAmbientPiIterate, pow_zero]
      exact hx
  | succ i ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ]
      apply ih
      rw [equalCharacteristicLubinTateAmbientPiEnd_apply]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg x) hx Nat.card_pos.ne'
      · rw [norm_mul]
        exact
          (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt
            (equalCharacteristicCompletedLevelUniformizer_norm_lt_one F n)

/-- Every direct theta source iterate has norm strictly below one. -/
theorem equalCharacteristicDirectThetaSourceIterate_norm_lt_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    ‖equalCharacteristicDirectThetaSourceIterate F n i‖ < 1 :=
  equalCharacteristicDirectTheta_sourceIterate_norm_lt_one_aux F n i
    (equalCharacteristicCompletedPrimitiveRoot F n)
    (equalCharacteristicCompletedPrimitiveRoot_norm_lt_one F n)

/-- Each source iterate as a point of the spectral valuation ring. -/
noncomputable def equalCharacteristicDirectThetaSourceIterateInteger
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  ⟨equalCharacteristicDirectThetaSourceIterate F n i, by
    change ‖equalCharacteristicDirectThetaSourceIterate F n i‖₊ ≤ 1
    exact_mod_cast
      (equalCharacteristicDirectThetaSourceIterate_norm_lt_one F n i).le⟩

/-- Coercing an integral source iterate returns the underlying field element. -/
@[simp]
theorem equalCharacteristicDirectThetaSourceIterateInteger_coe
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    ((equalCharacteristicDirectThetaSourceIterateInteger F n i :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicDirectThetaSourceIterate F n i :=
  rfl

/-- Each integral source iterate has norm strictly below one. -/
theorem equalCharacteristicDirectThetaSourceIterateInteger_norm_lt_one
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    ‖equalCharacteristicDirectThetaSourceIterateInteger F n i‖ < 1 := by
  change ‖equalCharacteristicDirectThetaSourceIterate F n i‖ < 1
  exact equalCharacteristicDirectThetaSourceIterate_norm_lt_one F n i

/-- Power series can be evaluated at every integral direct source iterate. -/
theorem equalCharacteristicDirectThetaSourceIterateInteger_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicDirectThetaSourceIterateInteger F n i) := by
  change Tendsto
    (fun m : ℕ ↦ equalCharacteristicDirectThetaSourceIterateInteger
      F n i ^ m) atTop (nhds 0)
  exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (equalCharacteristicDirectThetaSourceIterateInteger_norm_lt_one F n i)

/-- Evaluating `e_T` moves one step along the actual source orbit. -/
theorem equalCharacteristicDirectTheta_sourceLubinTate_evaluation
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n i : ℕ) :
    equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicDirectThetaSourceIterateInteger F n i)
        (equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i)
        (equalCharacteristicCompletedLubinTateSeries
          (PowerSeries.X : (AlgebraicClosure F.residueField)⟦X⟧)) =
      equalCharacteristicDirectThetaSourceIterateInteger F n (i + 1) := by
  rw [equalCharacteristicCompletedLubinTateSeries,
    map_add, map_pow, map_mul,
    equalCharacteristicCompletedLevelEvaluation_X,
    equalCharacteristicCompletedLevelEvaluation_C]
  apply Subtype.ext
  change
    ((equalCharacteristicDirectThetaSourceIterateInteger F n i :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) ^
          Nat.card F.residueField +
      ((equalCharacteristicCompletedLevelUniformizerInteger F n :
        Valued.integer (equalCharacteristicCompletedLevelField F n)) :
          equalCharacteristicCompletedLevelField F n) *
      ((equalCharacteristicDirectThetaSourceIterateInteger F n i :
        Valued.integer (equalCharacteristicCompletedLevelField F n)) :
          equalCharacteristicCompletedLevelField F n) =
      ((equalCharacteristicDirectThetaSourceIterateInteger F n (i + 1) :
        Valued.integer (equalCharacteristicCompletedLevelField F n)) :
          equalCharacteristicCompletedLevelField F n)
  rw [equalCharacteristicDirectThetaSourceIterateInteger_coe,
    equalCharacteristicDirectThetaSourceUniformizerInteger_coe,
    equalCharacteristicDirectThetaSourceIterateInteger_coe]
  rw [← equalCharacteristicLubinTateAmbientPiEnd_apply,
    equalCharacteristicDirectThetaSourceIterate,
    equalCharacteristicLubinTateAmbientPiEnd_iterate,
    ← equalCharacteristicLubinTateAmbientPiIterate_succ]
  rfl

private theorem equalCharacteristicDirectThetaEvaluation_hasEval_of_hasSubst
    (F : LocalField.{u, v} K) (n : ℕ)
    (x : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x)
    (a : ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧)
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n x hx a) := by
  exact ha.hasEval.map
    ( φ := equalCharacteristicCompletedLevelEvaluation F n x hx)
    (by
      rw [equalCharacteristicCompletedLevelEvaluation,
        PowerSeries.coe_eval₂Hom]
      exact PowerSeries.continuous_eval₂
        (equalCharacteristicDirectThetaCoefficientHom_continuous F n) hx)

private theorem equalCharacteristicDirectThetaEvaluation_subst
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

/-- The analytic value of the `i`-th direct Frobenius twist at the `i`-th
standard source iterate. -/
noncomputable def
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicDirectThetaSourceIterateInteger F n i)
    (equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i)
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)

/-- The evaluated Frobenius theta iterate is summable at the matching source iterate. -/
theorem
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_hasSum
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ) :
    HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m
              (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)) *
          equalCharacteristicDirectThetaSourceIterateInteger F n i ^ m)
      (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
        F u n i) := by
  rw [equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate,
    equalCharacteristicCompletedLevelEvaluation, PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (equalCharacteristicDirectThetaCoefficientHom_continuous F n)
    (equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i)
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)

/-- The Frobenius theta iterate admits evaluation at the matching source iterate. -/
theorem
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
        F u n i) := by
  rw [equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate]
  exact equalCharacteristicDirectThetaEvaluation_hasEval_of_hasSubst
    F n (equalCharacteristicDirectThetaSourceIterateInteger F n i)
    (equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i)
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate_hasSubst u i)

private theorem
    equalCharacteristicDirectThetaSeriesFrobeniusIterate_coeff_one_isUnit
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) (i : ℕ) :
    IsUnit (PowerSeries.coeff 1
      (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)) := by
  induction i with
  | zero =>
      rw [equalCharacteristicDirectThetaSeriesFrobeniusIterate_zero,
        equalCharacteristicDirectThetaSeries_coeff_one,
        PowerSeries.isUnit_iff_constantCoeff]
      apply isUnit_iff_ne_zero.mpr
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
        (equalCharacteristicSemilinearUnit_constantCoeff_ne_zero
          (u : k⟦X⟧)
          (by
            intro hzero
            have hunit := PowerSeries.isUnit_constantCoeff
              (u : k⟦X⟧) u.isUnit
            apply hunit.ne_zero
            simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero))
  | succ i ih =>
      rw [equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ,
        PowerSeries.coeff_map]
      exact IsUnit.map (equalCharacteristicPowerSeriesFrobenius k) ih

private theorem
    equalCharacteristicDirectThetaFrobeniusIterateCoefficientOne_isUnit
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ)
    (n i : ℕ) :
    IsUnit
      (equalCharacteristicCompletedLevelCoefficientHom F n
        (PowerSeries.coeff 1
          (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i))) :=
  IsUnit.map (equalCharacteristicCompletedLevelCoefficientHom F n)
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate_coeff_one_isUnit u i)

private theorem
    equalCharacteristicDirectThetaFrobeniusIterateAtZero_hasSum
    (F : LocalField.{u, v} K) (u : F.residueField⟦X⟧ˣ)
    (n i : ℕ) :
    HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m
              (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)) *
          (0 : Valued.integer
            (equalCharacteristicCompletedLevelField F n)) ^ m)
      0 := by
  have hterms :
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m
              (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)) *
          (0 : Valued.integer
            (equalCharacteristicCompletedLevelField F n)) ^ m) =
        fun _ ↦ 0 := by
    funext m
    cases m with
    | zero =>
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
          equalCharacteristicDirectThetaSeriesFrobeniusIterate_constantCoeff]
    | succ m => simp
  rw [hterms]
  exact hasSum_zero

private theorem
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_norm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ) :
    ‖equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate F u n i‖ =
      ‖equalCharacteristicDirectThetaSourceIterateInteger F n i‖ := by
  have h := integralPowerSeriesEvaluation_norm_sub
    (fun m : ℕ ↦
      equalCharacteristicCompletedLevelCoefficientHom F n
        (PowerSeries.coeff m
          (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)))
    (equalCharacteristicDirectThetaFrobeniusIterateCoefficientOne_isUnit
      F u n i)
    (equalCharacteristicDirectThetaSourceIterateInteger F n i) 0
    (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate F u n i) 0
    (equalCharacteristicDirectThetaSourceIterateInteger_norm_lt_one F n i)
    (by simp)
    (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_hasSum
      F u n i)
    (equalCharacteristicDirectThetaFrobeniusIterateAtZero_hasSum F u n i)
  simpa using h

/-- Analytic form of the `i`-th direct second identity. -/
theorem equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_succ
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ) :
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
        F u n (i + 1) =
      equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate F u n i ^
          Nat.card F.residueField +
        equalCharacteristicDirectThetaTargetUniformizerInteger F u n *
          equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
            F u n i := by
  let x := equalCharacteristicDirectThetaSourceIterateInteger F n i
  let hx := equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i
  let source := equalCharacteristicCompletedLubinTateSeries
    (PowerSeries.X : (AlgebraicClosure F.residueField)⟦X⟧)
  let target := equalCharacteristicCompletedLubinTateSeries
    (equalCharacteristicDirectCompletedTargetUniformizer u)
  let twist := equalCharacteristicDirectThetaSeriesFrobeniusIterate u i
  let nextTwist :=
    equalCharacteristicDirectThetaSeriesFrobeniusIterate u (i + 1)
  have hsourceEval : PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n x hx source) :=
    equalCharacteristicDirectThetaEvaluation_hasEval_of_hasSubst
      F n x hx source
      (equalCharacteristicCompletedLubinTateSeries_hasSubst
        (PowerSeries.X : (AlgebraicClosure F.residueField)⟦X⟧))
  have htwistEval : PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n x hx twist) :=
    equalCharacteristicDirectThetaEvaluation_hasEval_of_hasSubst
      F n x hx twist
      (equalCharacteristicDirectThetaSeriesFrobeniusIterate_hasSubst u i)
  have hleft := equalCharacteristicDirectThetaEvaluation_subst
    F n x hx source nextTwist
    (equalCharacteristicCompletedLubinTateSeries_hasSubst
      (PowerSeries.X : (AlgebraicClosure F.residueField)⟦X⟧)) hsourceEval
  have hright := equalCharacteristicDirectThetaEvaluation_subst
    F n x hx twist target
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate_hasSubst u i)
    htwistEval
  have hformal := congrArg
    (equalCharacteristicCompletedLevelEvaluation F n x hx)
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate_intertwines u i)
  have hevaluated :
      equalCharacteristicCompletedLevelEvaluation F n
          (equalCharacteristicCompletedLevelEvaluation F n x hx source)
          hsourceEval nextTwist =
        equalCharacteristicCompletedLevelEvaluation F n
          (equalCharacteristicCompletedLevelEvaluation F n x hx twist)
          htwistEval target := by
    calc
      _ = equalCharacteristicCompletedLevelEvaluation F n x hx
          (PowerSeries.subst source nextTwist) := hleft.symm
      _ = equalCharacteristicCompletedLevelEvaluation F n x hx
          (PowerSeries.subst twist target) := by
            simpa [source, nextTwist, twist, target] using hformal
      _ = _ := hright
  simp only [x, source,
    equalCharacteristicDirectTheta_sourceLubinTate_evaluation] at hevaluated
  simpa only [x, hx, source, target, twist, nextTwist,
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate,
    equalCharacteristicCompletedLubinTateSeries,
    map_add, map_pow, map_mul,
    equalCharacteristicCompletedLevelEvaluation_X,
    equalCharacteristicCompletedLevelEvaluation_C,
    equalCharacteristicDirectThetaTargetUniformizerInteger] using hevaluated

/-- Genuine analytic evaluation of the direct theta series at the standard
completed primitive root `lambda`. -/
noncomputable def equalCharacteristicDirectThetaAtCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicCompletedPrimitiveRootInteger F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicDirectThetaSeries u)

/-- The coefficient expansion defining the direct theta value converges. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_hasSum
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m (equalCharacteristicDirectThetaSeries u)) *
          equalCharacteristicCompletedPrimitiveRootInteger F n ^ m)
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n) := by
  rw [equalCharacteristicDirectThetaAtCompletedPrimitiveRoot,
    equalCharacteristicCompletedLevelEvaluation, PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (equalCharacteristicDirectThetaCoefficientHom_continuous F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicDirectThetaSeries u)

private theorem
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_zero
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate F u n 0 =
      equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n := by
  have hpoint :
      equalCharacteristicDirectThetaSourceIterateInteger F n 0 =
        equalCharacteristicCompletedPrimitiveRootInteger F n := by
    apply Subtype.ext
    change equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicCompletedLevelUniformizer F n) 0
        (equalCharacteristicCompletedPrimitiveRoot F n) =
      equalCharacteristicCompletedPrimitiveRoot F n
    rw [equalCharacteristicLubinTateAmbientPiIterate, pow_zero]
    rfl
  rw [equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate,
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot,
    equalCharacteristicDirectThetaSeriesFrobeniusIterate_zero]
  simp only [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  rw [hpoint]

/-- The standard primitive root is killed by the source parameter `T` at
division level `n + 1`. -/
private theorem equalCharacteristicDirectThetaSourceRoot_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (equalCharacteristicCompletedPrimitiveRoot F n) := by
  let z := equalCharacteristicLubinTateAmbientPiIterate F
    (equalCharacteristicCompletedLevelUniformizer F n) n
    (equalCharacteristicCompletedPrimitiveRoot F n)
  have hz := equalCharacteristicCompletedPrimitiveRoot_equation F n
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicCompletedLevelUniformizer F n) (n + 1)
      (equalCharacteristicCompletedPrimitiveRoot F n) = 0
  rw [show n + 1 = 1 + n by omega,
    equalCharacteristicLubinTateAmbientPiIterate_add,
    equalCharacteristicLubinTateAmbientPiIterate_one,
    equalCharacteristicLubinTateAmbientPiEnd_apply]
  change z ^ Nat.card F.residueField +
      equalCharacteristicCompletedLevelUniformizer F n * z = 0
  have hq : Nat.card F.residueField ≠ 0 := Nat.card_pos.ne'
  rw [← pow_sub_one_mul hq, ← add_mul, hz, zero_mul]

/-- The standard primitive root is not killed at source division level `n`. -/
private theorem equalCharacteristicDirectThetaSourceRoot_not_torsion_pred
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicCompletedLevelUniformizer F n) n
      (equalCharacteristicCompletedPrimitiveRoot F n) := by
  intro hpred
  have heq := equalCharacteristicCompletedPrimitiveRoot_equation F n
  rw [hpred, zero_pow, zero_add] at heq
  · have ht : equalCharacteristicCompletedLevelUniformizer F n ≠ 0 := by
      rw [equalCharacteristicCompletedLevelUniformizer]
      apply (map_ne_zero
        (algebraMap
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n))).2
      change (HahnSeries.single 1 1 :
        (AlgebraicClosure F.residueField)⸨X⸩) ≠ 0
      exact HahnSeries.single_ne_zero one_ne_zero
    exact ht heq
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- Iterating the evaluated second identity identifies the target `uT`
orbit of `theta(lambda)` with the successive twisted source evaluations. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_targetIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n i : ℕ) :
    equalCharacteristicLubinTateAmbientPiIterate F
        (equalCharacteristicDirectThetaTargetUniformizer F u n) i
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
          equalCharacteristicCompletedLevelField F n) =
      (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
        F u n i : equalCharacteristicCompletedLevelField F n) := by
  induction i with
  | zero =>
      rw [equalCharacteristicLubinTateAmbientPiIterate, pow_zero]
      exact congrArg Subtype.val
        (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_zero
          F u n).symm
  | succ i ih =>
      rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
        ← equalCharacteristicLubinTateAmbientPiEnd_iterate, ih,
        equalCharacteristicLubinTateAmbientPiEnd_apply]
      have h := congrArg
        (fun z : Valued.integer
            (equalCharacteristicCompletedLevelField F n) ↦
          (z : equalCharacteristicCompletedLevelField F n))
        (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_succ
          F u n i)
      change
        (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
            F u n (i + 1) :
          equalCharacteristicCompletedLevelField F n) =
        (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
            F u n i :
          equalCharacteristicCompletedLevelField F n) ^
            Nat.card F.residueField +
          (equalCharacteristicDirectThetaTargetUniformizerInteger F u n :
            equalCharacteristicCompletedLevelField F n) *
            (equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
              F u n i :
              equalCharacteristicCompletedLevelField F n) at h
      rw [equalCharacteristicDirectThetaTargetUniformizerInteger_coe] at h
      exact h.symm

/-- The direct theta value is killed by target `uT` at division level
`n + 1`. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_torsion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicDirectThetaTargetUniformizer F u n) (n + 1)
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
        equalCharacteristicCompletedLevelField F n) := by
  have hsource := equalCharacteristicDirectThetaSourceRoot_torsion F n
  change equalCharacteristicDirectThetaSourceIterate F n (n + 1) = 0
    at hsource
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicDirectThetaTargetUniformizer F u n) (n + 1)
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
        equalCharacteristicCompletedLevelField F n) = 0
  rw [equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_targetIterate]
  apply norm_eq_zero.mp
  change ‖equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
    F u n (n + 1)‖ = 0
  rw [equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_norm]
  change ‖equalCharacteristicDirectThetaSourceIterate F n (n + 1)‖ = 0
  rw [hsource, norm_zero]

/-- The target value is not killed at division level `n`. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_not_torsion_pred
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicDirectThetaTargetUniformizer F u n) n
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
        equalCharacteristicCompletedLevelField F n) := by
  intro htarget
  have hsource := equalCharacteristicDirectThetaSourceRoot_not_torsion_pred F n
  apply hsource
  change equalCharacteristicDirectThetaSourceIterate F n n = 0
  have htarget' := htarget
  change equalCharacteristicLubinTateAmbientPiIterate F
      (equalCharacteristicDirectThetaTargetUniformizer F u n) n
      (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
        equalCharacteristicCompletedLevelField F n) = 0 at htarget'
  rw [equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_targetIterate]
    at htarget'
  have hvalue :
      equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate
        F u n n = 0 := by
    apply Subtype.ext
    exact htarget'
  apply norm_eq_zero.mp
  change ‖equalCharacteristicDirectThetaSourceIterateInteger F n n‖ = 0
  rw [← equalCharacteristicDirectThetaFrobeniusIterateAtSourceIterate_norm,
    hvalue, norm_zero]

/-- Hence `theta(lambda)` is a primitive target `uT`-division point at
division level `n + 1`. -/
theorem equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_isPrimitive
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    IsEqualCharacteristicLubinTateAmbientTorsion F
        (equalCharacteristicDirectThetaTargetUniformizer F u n) (n + 1)
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
          equalCharacteristicCompletedLevelField F n) ∧
      ¬ IsEqualCharacteristicLubinTateAmbientTorsion F
        (equalCharacteristicDirectThetaTargetUniformizer F u n) n
        (equalCharacteristicDirectThetaAtCompletedPrimitiveRoot F u n :
          equalCharacteristicCompletedLevelField F n) :=
  ⟨equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_torsion F u n,
    equalCharacteristicDirectThetaAtCompletedPrimitiveRoot_not_torsion_pred
      F u n⟩

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectBracketAtCompletedLevel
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
# The completed theta-intertwining theorem: the formal standard bracket at a completed division point

The first theta identity uses the independently constructed formal bracket,
whereas the completed Frobenius lift acts through the finite bracket from
the finite Lubin–Tate bracket construction.  This file proves that the two actions agree on the chosen primitive
division point.  The proof analytically evaluates the recursive identity

`[a](x) = a₀x + [tail(a)](e_T(x))`

and follows the source torsion orbit until the finite bracket terminates.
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

 instance equalCharacteristicDirectBracketLevelCharP
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic] (n : ℕ) :
    CharP (equalCharacteristicCompletedLevelField F n)
      F.residueCharacteristic :=
  charP_of_injective_algebraMap
    (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)).injective
    F.residueCharacteristic

noncomputable local instance equalCharacteristicDirectBracketBaseValuationIsNontrivial
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial F.residueField

noncomputable local instance equalCharacteristicDirectBracketBaseValuationRankOne
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne F.residueField

noncomputable local instance equalCharacteristicDirectBracketBaseNormedField
    (F : LocalField.{u, v} K) :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedBaseNormedField F.residueField

noncomputable local instance equalCharacteristicDirectBracketLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

noncomputable local instance equalCharacteristicDirectBracketLevelIsUltrametric
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelIsUltrametric F n

noncomputable local instance equalCharacteristicDirectBracketLevelCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCompleteSpace F n

noncomputable local instance equalCharacteristicDirectBracketLevelValued
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  equalCharacteristicCompletedLevelValued F n

noncomputable local instance equalCharacteristicDirectBracketIntegerLinearTopology
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedLevelField F n))
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerLinearTopology

noncomputable local instance equalCharacteristicDirectBracketIntegerCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerCompleteSpace

noncomputable local instance equalCharacteristicDirectBracketIntegerUniformAddGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerIsUniformAddGroup

 noncomputable local instance
    equalCharacteristicDirectBracketCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace ((AlgebraicClosure F.residueField)⟦X⟧) := ⊥

private theorem equalCharacteristicDirectBracketCoefficientHom_continuous
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous (equalCharacteristicCompletedLevelCoefficientHom F n) :=
  continuous_of_discreteTopology

 noncomputable local instance equalCharacteristicDirectBracketCoefficientAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra ((AlgebraicClosure F.residueField)⟦X⟧)
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  (equalCharacteristicCompletedLevelCoefficientHom F n).toAlgebra

/-- Genuine analytic value of the standard formal bracket at the `i`-th
point of the source orbit. -/
noncomputable def equalCharacteristicCompletedDirectBracketAtSourceIterate
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n i : ℕ) (a : F.residueField⟦X⟧) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicDirectThetaSourceIterateInteger F n i)
    (equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i)
    (equalCharacteristicCompletedDirectBracket a)

private theorem equalCharacteristicDirectBracketEvaluation_hasEval_of_hasSubst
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
        (equalCharacteristicDirectBracketCoefficientHom_continuous F n) hx)

private theorem equalCharacteristicDirectBracketEvaluation_subst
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

private theorem equalCharacteristicCompletedLevelEvaluation_eq_of_point_eq
    (F : LocalField.{u, v} K) (n : ℕ)
    (x y : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) :
    equalCharacteristicCompletedLevelEvaluation F n x hx =
      equalCharacteristicCompletedLevelEvaluation F n y hy := by
  subst y
  rfl

private theorem equalCharacteristicCompletedLevelCoefficientHom_C_base
    (F : LocalField.{u, v} K) (n : ℕ) (c : F.residueField) :
    ((equalCharacteristicCompletedLevelCoefficientHom F n
        (PowerSeries.C
          (algebraMap F.residueField (AlgebraicClosure F.residueField) c)) :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicCompletedLevelResidueHom F n c := by
  change algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      (((equalCharacteristicPowerSeriesToCompletedInteger F.residueField)
        (PowerSeries.C
          (algebraMap F.residueField (AlgebraicClosure F.residueField) c)) :
        Valued.integer
          (equalCharacteristicCompletedUnramifiedField F.residueField)) :
        equalCharacteristicCompletedUnramifiedField F.residueField) =
    algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      ((laurentSeriesCoefficientMap
        (algebraMap F.residueField (AlgebraicClosure F.residueField)))
        (algebraMap F.residueField F.residueField⸨X⸩ c))
  apply congrArg (algebraMap
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n))
  change
    ((PowerSeries.C
      (algebraMap F.residueField (AlgebraicClosure F.residueField) c) :
        (AlgebraicClosure F.residueField)⟦X⟧) :
          (AlgebraicClosure F.residueField)⸨X⸩) = _
  rw [HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply,
    laurentSeriesCoefficientMap_C]

/-- Analytic version of the recursive bracket identity along the standard
source orbit. -/
theorem equalCharacteristicCompletedDirectBracketAtSourceIterate_recursion
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n i : ℕ) (a : F.residueField⟦X⟧) :
    ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n i a :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicCompletedLevelResidueHom F n
          (PowerSeries.coeff 0 a) *
        equalCharacteristicDirectThetaSourceIterate F n i +
      ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n (i + 1)
          (equalCharacteristicPowerSeriesTail a) :
        Valued.integer (equalCharacteristicCompletedLevelField F n)) :
          equalCharacteristicCompletedLevelField F n) := by
  let x := equalCharacteristicDirectThetaSourceIterateInteger F n i
  let hx := equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i
  let E := equalCharacteristicCompletedLubinTateSeries
    (k := F.residueField)
    (PowerSeries.X : (AlgebraicClosure F.residueField)⟦X⟧)
  let H := equalCharacteristicCompletedDirectBracket
    (equalCharacteristicPowerSeriesTail a)
  have hE : PowerSeries.HasSubst E :=
    equalCharacteristicCompletedLubinTateSeries_hasSubst _
  have hEeval : PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n x hx E) :=
    equalCharacteristicDirectBracketEvaluation_hasEval_of_hasSubst
      F n x hx E hE
  have hsubst := equalCharacteristicDirectBracketEvaluation_subst F n x hx
    E H hE hEeval
  have hformal := congrArg
    (equalCharacteristicCompletedLevelEvaluation F n x hx)
    (equalCharacteristicCompletedDirectBracket_recursion a)
  rw [map_add, map_mul,
    equalCharacteristicCompletedLevelEvaluation_X,
    equalCharacteristicCompletedLevelEvaluation_C] at hformal
  have hsource := equalCharacteristicDirectTheta_sourceLubinTate_evaluation
    F n i
  change equalCharacteristicCompletedLevelEvaluation F n x hx E =
      equalCharacteristicDirectThetaSourceIterateInteger F n (i + 1)
    at hsource
  have htail :
      equalCharacteristicCompletedLevelEvaluation F n x hx
          (PowerSeries.subst E H) =
        equalCharacteristicCompletedDirectBracketAtSourceIterate F n (i + 1)
          (equalCharacteristicPowerSeriesTail a) := by
    calc
      _ = equalCharacteristicCompletedLevelEvaluation F n
          (equalCharacteristicCompletedLevelEvaluation F n x hx E) hEeval H :=
        hsubst
      _ = _ := by
        exact DFunLike.congr_fun
          (equalCharacteristicCompletedLevelEvaluation_eq_of_point_eq F n
            (equalCharacteristicCompletedLevelEvaluation F n x hx E)
            (equalCharacteristicDirectThetaSourceIterateInteger F n (i + 1))
            hEeval
            (equalCharacteristicDirectThetaSourceIterateInteger_hasEval
              F n (i + 1)) hsource) H
  rw [htail] at hformal
  have hcoerce := congrArg
    (fun z : Valued.integer (equalCharacteristicCompletedLevelField F n) ↦
      (z : equalCharacteristicCompletedLevelField F n)) hformal
  change
    ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n i a :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) = _
  rw [← equalCharacteristicDirectThetaSourceIterateInteger_coe F n i]
  rw [← equalCharacteristicCompletedLevelCoefficientHom_C_base F n
    (PowerSeries.coeff 0 a)]
  simpa [equalCharacteristicCompletedDirectBracketAtSourceIterate,
    x, hx, H, E, map_add, map_mul] using hcoerce

/-- On a point killed at level `m`, the analytic formal bracket equals the
finite the finite Lubin–Tate bracket construction bracket with `m` terms. -/
theorem equalCharacteristicCompletedDirectBracketAtSourceIterate_eq_ambient
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n m i : ℕ) (a : F.residueField⟦X⟧)
    (htorsion : IsEqualCharacteristicLubinTateAmbientTorsion F
      (equalCharacteristicCompletedLevelUniformizer F n) m
      (equalCharacteristicDirectThetaSourceIterate F n i)) :
    ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n i a :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) m a
        (equalCharacteristicDirectThetaSourceIterate F n i) := by
  induction m generalizing i a with
  | zero =>
      change equalCharacteristicDirectThetaSourceIterate F n i = 0 at htorsion
      have hxi : equalCharacteristicDirectThetaSourceIterateInteger F n i = 0 := by
        apply Subtype.ext
        exact htorsion
      rw [equalCharacteristicLubinTateAmbientBracket_apply]
      simp only [Finset.range_zero, Finset.sum_empty]
      let x := equalCharacteristicDirectThetaSourceIterateInteger F n i
      let hx := equalCharacteristicDirectThetaSourceIterateInteger_hasEval F n i
      let H := equalCharacteristicCompletedDirectBracket a
      have heval := DFunLike.congr_fun
        (equalCharacteristicCompletedLevelEvaluation_eq_of_point_eq F n
          x 0 hx PowerSeries.HasEval.zero hxi) H
      change ((equalCharacteristicCompletedLevelEvaluation F n x hx H :
        Valued.integer (equalCharacteristicCompletedLevelField F n)) :
          equalCharacteristicCompletedLevelField F n) = 0
      rw [heval]
      have hsub :
          equalCharacteristicCompletedLevelEvaluation F n 0
              PowerSeries.HasEval.zero H = 0 := by
        rw [equalCharacteristicCompletedLevelEvaluation,
          PowerSeries.coe_eval₂Hom]
        apply HasSum.unique
          (PowerSeries.hasSum_eval₂
            (equalCharacteristicDirectBracketCoefficientHom_continuous F n)
            PowerSeries.HasEval.zero H)
        have hterm :
            (fun d : ℕ ↦
              equalCharacteristicCompletedLevelCoefficientHom F n
                  (PowerSeries.coeff d H) *
                (0 : Valued.integer
                  (equalCharacteristicCompletedLevelField F n)) ^ d) =
              (fun _ : ℕ ↦ (0 : Valued.integer
                (equalCharacteristicCompletedLevelField F n))) := by
          funext d
          cases d with
          | zero =>
              simp [H, PowerSeries.coeff_zero_eq_constantCoeff_apply,
                equalCharacteristicCompletedDirectBracket_constantCoeff]
          | succ d => simp
        rw [hterm]
        exact hasSum_zero
      exact congrArg Subtype.val hsub
  | succ m ih =>
      have hsourceSucc :
          equalCharacteristicDirectThetaSourceIterate F n (i + 1) =
            equalCharacteristicLubinTateAmbientPiEnd F
              (equalCharacteristicCompletedLevelUniformizer F n)
              (equalCharacteristicDirectThetaSourceIterate F n i) := by
        change equalCharacteristicLubinTateAmbientPiIterate F
            (equalCharacteristicCompletedLevelUniformizer F n) (i + 1)
            (equalCharacteristicCompletedPrimitiveRoot F n) =
          equalCharacteristicLubinTateAmbientPiEnd F
            (equalCharacteristicCompletedLevelUniformizer F n)
            (equalCharacteristicLubinTateAmbientPiIterate F
              (equalCharacteristicCompletedLevelUniformizer F n) i
              (equalCharacteristicCompletedPrimitiveRoot F n))
        rw [equalCharacteristicLubinTateAmbientPiIterate_succ,
          ← equalCharacteristicLubinTateAmbientPiEnd_iterate]
      have hnext : IsEqualCharacteristicLubinTateAmbientTorsion F
          (equalCharacteristicCompletedLevelUniformizer F n) m
          (equalCharacteristicDirectThetaSourceIterate F n (i + 1)) := by
        change equalCharacteristicLubinTateAmbientPiIterate F
            (equalCharacteristicCompletedLevelUniformizer F n) m
            (equalCharacteristicDirectThetaSourceIterate F n (i + 1)) = 0
        change equalCharacteristicLubinTateAmbientPiIterate F
            (equalCharacteristicCompletedLevelUniformizer F n) (m + 1)
            (equalCharacteristicDirectThetaSourceIterate F n i) = 0 at htorsion
        rw [equalCharacteristicLubinTateAmbientPiIterate_succ] at htorsion
        rw [hsourceSucc]
        exact htorsion
      rw [equalCharacteristicCompletedDirectBracketAtSourceIterate_recursion,
        ih (i := i + 1) (a := equalCharacteristicPowerSeriesTail a) hnext,
        equalCharacteristicLubinTateAmbientBracket_succ_apply]
      rw [hsourceSucc]

/-- At the chosen primitive point, the analytic formal bracket is exactly
the finite bracket used to define the completed Galois action. -/
theorem equalCharacteristicCompletedDirectBracketAtPrimitiveRoot_eq_ambient
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧) :
    ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n 0 a :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) (n + 1) a
        (equalCharacteristicCompletedPrimitiveRoot F n) := by
  have h := equalCharacteristicCompletedDirectBracketAtSourceIterate_eq_ambient
    F n (n + 1) 0 a (equalCharacteristicCompletedPrimitiveRoot_torsion F n)
  change
    ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n 0 a :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicLubinTateAmbientBracket F
        (equalCharacteristicCompletedLevelResidueHom F n)
        (equalCharacteristicCompletedLevelUniformizer F n) (n + 1) a
        (equalCharacteristicCompletedPrimitiveRoot F n) at h
  exact h

/-- Unit specialization: the formal standard `[a]` at the primitive point
is the completed unit root used by the prescribed Frobenius lift. -/
theorem equalCharacteristicCompletedDirectBracketAtPrimitiveRoot_eq_unitRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    ((equalCharacteristicCompletedDirectBracketAtSourceIterate F n 0
        (a : F.residueField⟦X⟧) :
      Valued.integer (equalCharacteristicCompletedLevelField F n)) :
        equalCharacteristicCompletedLevelField F n) =
      equalCharacteristicCompletedUnitRoot F n a := by
  exact equalCharacteristicCompletedDirectBracketAtPrimitiveRoot_eq_ambient
    F n (a : F.residueField⟦X⟧)

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusLift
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
# The completed theta-intertwining theorem: a prescribed Frobenius lift on the completed level

Arithmetic Frobenius on `(AlgebraicClosure κ)((T))` fixes the primitive
Lubin--Tate polynomial.  Using its primitive power basis, we extend
Frobenius to the completed level while prescribing the image of the
primitive point to be a chosen unit bracket.  The resulting semilinear field
endomorphism is surjective because that bracket is again a primitive
generator.
-/

noncomputable section

open scoped LaurentSeries Polynomial PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicCompletedFrobeniusLiftBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

/-- The ordinary completed-base algebra structure on the splitting field,
named explicitly so it can coexist with its Frobenius twist. -/
@[reducible]
noncomputable def equalCharacteristicCompletedLevelOriginalAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  inferInstance

/-- The codomain algebra structure whose scalar map is arithmetic
Frobenius followed by the ordinary scalar inclusion. -/
@[reducible]
noncomputable def equalCharacteristicCompletedLevelFrobeniusAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) :=
  RingHom.toAlgebra
    ((algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)).comp
      (equalCharacteristicCompletedUnramifiedFrobenius F.residueField).toAlgHom.toRingHom)

/-- The twisted level algebra map applies completed Frobenius before scalar extension. -/
theorem equalCharacteristicCompletedLevelFrobeniusAlgebra_algebraMap
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : equalCharacteristicCompletedUnramifiedField F.residueField) :
    @algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        _ _ (equalCharacteristicCompletedLevelFrobeniusAlgebra F n) a =
      algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (equalCharacteristicCompletedUnramifiedFrobenius F.residueField a) :=
  rfl

/-- Arithmetic Frobenius fixes the completed primitive polynomial because
all of its coefficients descend to `κ((T))`. -/
theorem equalCharacteristicCompletedPrimitivePolynomial_frobenius
    (F : LocalField.{u, v} K) (n : ℕ) :
    (equalCharacteristicCompletedPrimitivePolynomial F n).map
        (equalCharacteristicCompletedUnramifiedFrobenius F.residueField).toAlgHom.toRingHom =
      equalCharacteristicCompletedPrimitivePolynomial F n := by
  unfold equalCharacteristicCompletedPrimitivePolynomial
  have hcomp :
      ((equalCharacteristicCompletedUnramifiedFrobenius F.residueField).toAlgHom.toRingHom).comp
          (algebraMap F.residueField⸨X⸩
            (equalCharacteristicCompletedUnramifiedField F.residueField)) =
        algebraMap F.residueField⸨X⸩
          (equalCharacteristicCompletedUnramifiedField F.residueField) := by
    apply RingHom.ext
    intro a
    exact
      (equalCharacteristicCompletedUnramifiedFrobenius F.residueField).commutes a
  rw [Polynomial.map_map, hcomp]

/-- A unit bracket is a root of the primitive minimal polynomial for the
Frobenius-twisted codomain algebra structure. -/
theorem equalCharacteristicCompletedUnitRoot_aeval_minpoly_frobenius
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    @Polynomial.aeval
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        _ _ (equalCharacteristicCompletedLevelFrobeniusAlgebra F n)
        (equalCharacteristicCompletedUnitRoot F n a)
        (minpoly (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedPrimitiveRoot F n)) = 0 := by
  rw [equalCharacteristicCompletedPrimitiveRoot_minpoly]
  change Polynomial.eval₂
      ((algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n)).comp
        (equalCharacteristicCompletedUnramifiedFrobenius F.residueField).toAlgHom.toRingHom)
      (equalCharacteristicCompletedUnitRoot F n a)
      (equalCharacteristicCompletedPrimitivePolynomial F n) = 0
  rw [← Polynomial.eval₂_map,
    equalCharacteristicCompletedPrimitivePolynomial_frobenius]
  rw [← Polynomial.eval_map]
  exact equalCharacteristicCompletedUnitRoot_isRoot F n a

/-- The semilinear algebra homomorphism extending arithmetic Frobenius and
sending the primitive point to the prescribed unit bracket. -/
noncomputable def equalCharacteristicCompletedFrobeniusLiftAlgHom
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    @AlgHom
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      (equalCharacteristicCompletedLevelField F n)
      _ _ _
      (equalCharacteristicCompletedLevelOriginalAlgebra F n)
      (equalCharacteristicCompletedLevelFrobeniusAlgebra F n) :=
  @PowerBasis.lift
    (equalCharacteristicCompletedLevelField F n) _
    (equalCharacteristicCompletedUnramifiedField F.residueField) _
    (equalCharacteristicCompletedLevelOriginalAlgebra F n)
    (equalCharacteristicCompletedLevelField F n) _
    (equalCharacteristicCompletedLevelFrobeniusAlgebra F n)
    (equalCharacteristicCompletedPrimitivePowerBasis F n)
    (equalCharacteristicCompletedUnitRoot F n a) (by
      rw [equalCharacteristicCompletedPrimitivePowerBasis_gen]
      exact equalCharacteristicCompletedUnitRoot_aeval_minpoly_frobenius F n a)

/-- The semilinear Frobenius homomorphism sends the primitive root to its unit transform. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusLiftAlgHom_primitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedFrobeniusLiftAlgHom F n a
        (equalCharacteristicCompletedPrimitiveRoot F n) =
      equalCharacteristicCompletedUnitRoot F n a := by
  change equalCharacteristicCompletedFrobeniusLiftAlgHom F n a
      (equalCharacteristicCompletedPrimitivePowerBasis F n).gen = _
  exact @PowerBasis.lift_gen
    (equalCharacteristicCompletedLevelField F n) _
    (equalCharacteristicCompletedUnramifiedField F.residueField) _
    (equalCharacteristicCompletedLevelOriginalAlgebra F n)
    (equalCharacteristicCompletedLevelField F n) _
    (equalCharacteristicCompletedLevelFrobeniusAlgebra F n)
    (equalCharacteristicCompletedPrimitivePowerBasis F n)
    (equalCharacteristicCompletedUnitRoot F n a)
    (equalCharacteristicCompletedUnitRoot_aeval_minpoly_frobenius F n a)

/-- The underlying field homomorphism of the prescribed Frobenius lift. -/
noncomputable def equalCharacteristicCompletedFrobeniusLift
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedLevelField F n →+*
      equalCharacteristicCompletedLevelField F n :=
  @AlgHom.toRingHom
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n)
    (equalCharacteristicCompletedLevelField F n)
    _ _ _
    (equalCharacteristicCompletedLevelOriginalAlgebra F n)
    (equalCharacteristicCompletedLevelFrobeniusAlgebra F n)
    (equalCharacteristicCompletedFrobeniusLiftAlgHom F n a)

/-- The Frobenius lift acts on base scalars by completed Frobenius. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusLift_algebraMap
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ)
    (b : equalCharacteristicCompletedUnramifiedField F.residueField) :
    equalCharacteristicCompletedFrobeniusLift F n a
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n) b) =
      algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (equalCharacteristicCompletedUnramifiedFrobenius F.residueField b) := by
  change equalCharacteristicCompletedFrobeniusLiftAlgHom F n a
      (@algebraMap
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        _ _ (equalCharacteristicCompletedLevelOriginalAlgebra F n) b) =
    @algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n)
      _ _ (equalCharacteristicCompletedLevelFrobeniusAlgebra F n) b
  exact @AlgHom.commutes
    (equalCharacteristicCompletedUnramifiedField F.residueField)
    (equalCharacteristicCompletedLevelField F n)
    (equalCharacteristicCompletedLevelField F n)
    _ _ _
    (equalCharacteristicCompletedLevelOriginalAlgebra F n)
    (equalCharacteristicCompletedLevelFrobeniusAlgebra F n)
    (equalCharacteristicCompletedFrobeniusLiftAlgHom F n a) b

/-- The Frobenius lift sends the primitive root to the corresponding unit root. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusLift_primitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedFrobeniusLift F n a
        (equalCharacteristicCompletedPrimitiveRoot F n) =
      equalCharacteristicCompletedUnitRoot F n a :=
  by
    change equalCharacteristicCompletedFrobeniusLiftAlgHom F n a
        (equalCharacteristicCompletedPrimitiveRoot F n) = _
    exact equalCharacteristicCompletedFrobeniusLiftAlgHom_primitiveRoot F n a

/-- The prescribed semilinear Frobenius lift is onto: its range contains
the whole completed base and the primitive generator given by the unit
bracket. -/
theorem equalCharacteristicCompletedFrobeniusLift_surjective
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    Function.Surjective (equalCharacteristicCompletedFrobeniusLift F n a) := by
  let A := equalCharacteristicCompletedUnramifiedField F.residueField
  let E := equalCharacteristicCompletedLevelField F n
  let δ : E →+* E := equalCharacteristicCompletedFrobeniusLift F n a
  let R : Subring E := δ.range
  have hbase (b : A) : algebraMap A E b ∈ R := by
    refine ⟨algebraMap A E
      ((equalCharacteristicCompletedUnramifiedFrobenius F.residueField).symm b), ?_⟩
    change δ (algebraMap A E
      ((equalCharacteristicCompletedUnramifiedFrobenius F.residueField).symm b)) =
        algebraMap A E b
    rw [show δ = equalCharacteristicCompletedFrobeniusLift F n a by rfl,
      equalCharacteristicCompletedFrobeniusLift_algebraMap,
      (equalCharacteristicCompletedUnramifiedFrobenius
        F.residueField).apply_symm_apply]
  let S : Subalgebra A E :=
    { R with
      algebraMap_mem' := hbase }
  have hy : equalCharacteristicCompletedUnitRoot F n a ∈ S := by
    refine ⟨equalCharacteristicCompletedPrimitiveRoot F n, ?_⟩
    exact equalCharacteristicCompletedFrobeniusLift_primitiveRoot F n a
  have hle :
      Algebra.adjoin A
          ({equalCharacteristicCompletedUnitRoot F n a} : Set E) ≤ S := by
    apply Algebra.adjoin_le
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact hy
  rw [show Algebra.adjoin A
      ({equalCharacteristicCompletedUnitRoot F n a} : Set E) = ⊤ by
        exact equalCharacteristicCompletedUnitRoot_adjoin_eq_top F n a] at hle
  have hS : S = ⊤ := top_unique hle
  intro z
  have hz : z ∈ S := by rw [hS]; trivial
  exact hz

/-- The actual field automorphism extending arithmetic Frobenius and acting
on the primitive point by the prescribed unit bracket. -/
noncomputable def equalCharacteristicCompletedFrobeniusLiftEquiv
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedLevelField F n ≃+*
      equalCharacteristicCompletedLevelField F n :=
  RingEquiv.ofBijective (equalCharacteristicCompletedFrobeniusLift F n a)
    ⟨(equalCharacteristicCompletedFrobeniusLift F n a).injective,
      equalCharacteristicCompletedFrobeniusLift_surjective F n a⟩

/-- The Frobenius lift equivalence acts on base scalars by completed Frobenius. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ)
    (b : equalCharacteristicCompletedUnramifiedField F.residueField) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n a
        (algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n) b) =
      algebraMap (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (equalCharacteristicCompletedUnramifiedFrobenius F.residueField b) :=
  equalCharacteristicCompletedFrobeniusLift_algebraMap F n a b

/-- The Frobenius lift equivalence sends the primitive root to its unit transform. -/
@[simp]
theorem equalCharacteristicCompletedFrobeniusLiftEquiv_primitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedFrobeniusLiftEquiv F n a
        (equalCharacteristicCompletedPrimitiveRoot F n) =
      equalCharacteristicCompletedUnitRoot F n a :=
  equalCharacteristicCompletedFrobeniusLift_primitiveRoot F n a

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.CompletedFrobeniusContinuity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: continuity of the standard completed Frobenius lift

For every prescribed bracket unit `a`, pullback of the completed-level
spectral norm along the semilinear Frobenius lift is a power-multiplicative
algebra norm extending the original norm of the completed maximal-unramified
base.  Spectral-norm uniqueness therefore makes the lift an isometry and in
particular continuous.  We also name the `a = u⁻¹` specialization used
directly in the completed theta-intertwining theorem.
-/

noncomputable section

open scoped LaurentSeries NNReal Polynomial PowerSeries Topology Valued WithZero


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicFrobeniusContinuityBaseAlgebra
    (F : LocalField.{u, v} K) :
    Algebra F.residueField⸨X⸩
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  laurentSeriesCoefficientAlgebra

noncomputable local instance
    equalCharacteristicFrobeniusContinuityBaseValuationIsNontrivial
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial k

noncomputable local instance
    equalCharacteristicFrobeniusContinuityBaseValuationRankOne
    (k : Type v) [Field k] :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField k) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne k

@[reducible]
noncomputable local instance equalCharacteristicFrobeniusContinuityBaseNormedField
    (k : Type v) [Field k] :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField k) :=
  equalCharacteristicCompletedBaseNormedField k

@[reducible]
noncomputable local instance equalCharacteristicFrobeniusContinuityLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

/-- Base arithmetic Frobenius preserves the rank-one norm. -/
 theorem equalCharacteristicCompletedFrobeniusBase_norm
    (F : LocalField.{u, v} K)
    (b : equalCharacteristicCompletedUnramifiedField F.residueField) :
    ‖equalCharacteristicCompletedUnramifiedFrobenius F.residueField b‖ =
      ‖b‖ := by
  simp only [Valued.toNormedField.norm_def]
  apply congrArg (fun z =>
    ((Valuation.RankOne.hom
      (Valued.v : Valuation
        (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰) z : ℝ≥0) : ℝ))
  exact ((Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).restrict_inj).mpr
    (equalCharacteristicCompletedUnramifiedFrobenius_valuation F.residueField b)

/-- Pullback of the standard completed-level spectral norm by the
prescribed-bracket Frobenius lift. -/
noncomputable def equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    AlgebraNorm
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) where
  toFun x := ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n a x‖
  map_zero' := by simp
  add_le' x y := by
    rw [map_add]
    exact norm_add_le _ _
  neg' x := by simp
  mul_le' x y := by
    rw [map_mul, norm_mul]
  eq_zero_of_map_eq_zero' x hx := by
    apply (equalCharacteristicCompletedFrobeniusLiftEquiv F n a).injective
    rw [map_zero]
    exact norm_eq_zero.mp hx
  smul' b x := by
    rw [Algebra.smul_def, map_mul,
      equalCharacteristicCompletedFrobeniusLiftEquiv_algebraMap,
      norm_mul]
    congr 1
    change spectralNorm
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n)
        (algebraMap
          (equalCharacteristicCompletedUnramifiedField F.residueField)
          (equalCharacteristicCompletedLevelField F n)
          (equalCharacteristicCompletedUnramifiedFrobenius
            F.residueField b)) = ‖b‖
    rw [spectralNorm_extends,
      equalCharacteristicCompletedFrobeniusBase_norm]

/-- The pulled-back norm is power-multiplicative. -/
theorem equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm_isPowMul
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    IsPowMul (equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm F n a) := by
  intro x m _hm
  change
    ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n a (x ^ m)‖ =
      ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n a x‖ ^ m
  rw [map_pow, norm_pow]

/-- Spectral-norm uniqueness identifies the pullback norm with the original
completed-level norm. -/
theorem equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm_eq
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm F n a =
      spectralAlgNorm
        (equalCharacteristicCompletedUnramifiedField F.residueField)
        (equalCharacteristicCompletedLevelField F n) :=
  spectralNorm_unique
    (equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm_isPowMul F n a)

/-- Every prescribed-bracket standard completed Frobenius lift preserves
the spectral norm. -/
theorem equalCharacteristicCompletedFrobeniusLiftEquiv_norm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ)
    (x : equalCharacteristicCompletedLevelField F n) :
    ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n a x‖ = ‖x‖ := by
  have h := DFunLike.congr_fun
    (equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm_eq F n a) x
  change equalCharacteristicCompletedFrobeniusPullbackAlgebraNorm F n a x =
    spectralAlgNorm
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) x
  exact h

/-- Every prescribed-bracket standard completed Frobenius lift is an
isometry. -/
theorem equalCharacteristicCompletedFrobeniusLiftEquiv_isometry
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    Isometry (equalCharacteristicCompletedFrobeniusLiftEquiv F n a) :=
  AddMonoidHomClass.isometry_of_norm
    (equalCharacteristicCompletedFrobeniusLiftEquiv F n a)
    (equalCharacteristicCompletedFrobeniusLiftEquiv_norm F n a)

/-- Every prescribed-bracket standard completed Frobenius lift is
continuous for the spectral-norm topology. -/
theorem equalCharacteristicCompletedFrobeniusLiftEquiv_continuous
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (n : ℕ) (a : F.residueField⟦X⟧ˣ) :
    Continuous (equalCharacteristicCompletedFrobeniusLiftEquiv F n a) :=
  (equalCharacteristicCompletedFrobeniusLiftEquiv_isometry F n a).continuous

/-- The completed theta-intertwining theorem specialization preserves the spectral norm. -/
theorem equalCharacteristicCompletedFrobeniusLift_norm
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ)
    (x : equalCharacteristicCompletedLevelField F n) :
    ‖equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹ x‖ = ‖x‖ :=
  equalCharacteristicCompletedFrobeniusLiftEquiv_norm F n u⁻¹ x

/-- The completed theta-intertwining theorem specialization is an isometry. -/
theorem equalCharacteristicCompletedFrobeniusLift_isometry
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Isometry (equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹) :=
  equalCharacteristicCompletedFrobeniusLiftEquiv_isometry F n u⁻¹

/-- The completed theta-intertwining theorem specialization is continuous for the standard completed-level
spectral-norm topology. -/
theorem equalCharacteristicCompletedFrobeniusLift_continuous
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Continuous (equalCharacteristicCompletedFrobeniusLiftEquiv F n u⁻¹) :=
  (equalCharacteristicCompletedFrobeniusLift_isometry F u n).continuous

end EqualCharacteristic
end LubinTate

end

end
