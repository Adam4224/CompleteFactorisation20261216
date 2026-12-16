-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0114
public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0094
public import DZ436.P0079
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedUniformizerThetaFixed
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Fixedness of completed p-adic changed-uniformizer theta values

The Frobenius lift whose primitive-point action is indexed by the inverse
unit is the genuine diagonal action relevant to change of uniformizer.
Semilinear evaluation changes theta coefficients by Witt Frobenius, while
the first changed-uniformizer identity changes the evaluation point by the
unit itself.  The unit and inverse-unit actions cancel, so the actual
convergent theta value is fixed.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

 noncomputable local instance (priority := 50)
    padicCompletedThetaFixedWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

 noncomputable local instance
    padicCompletedThetaFixedTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

 noncomputable local instance
    padicCompletedThetaFixedTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    padicCompletedThetaFixedTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

private theorem padicCompletedThetaFixedEvaluation_eq_of_point_eq
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x y : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y) :
    padicCompletedLevelPowerSeriesEval p n x hx =
      padicCompletedLevelPowerSeriesEval p n y hy := by
  subst y
  rfl

/-- On the genuine multiplicative primitive point, the multiplicative
unit action cancels the inverse-unit action prescribed by the diagonal
completed Frobenius lift. -/
theorem padicCompletedDiagonalFrobenius_multiplicativeUnitAction
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let r :=
      padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
    let x := padicCompletedMultiplicativePrimitivePoint p n
    let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (r x)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
          p n u⁻¹ x hx)
        (u : (padicLocalField p).valuationSubring) =
      x := by
  let r :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  have hpoint :
      r x =
        padicCompletedMultiplicativePrimitivePointUnitAction p u⁻¹ n := by
    simpa only [r, x] using
      padicCompletedUnitFrobeniusIntegerEquiv_multiplicativePrimitivePoint
        p n u⁻¹
  have htransport :=
    DFunLike.congr_fun
      (padicCompletedThetaFixedEvaluation_eq_of_point_eq p n
        (r x)
        (padicCompletedMultiplicativePrimitivePointUnitAction p u⁻¹ n)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
          p n u⁻¹ x hx)
        (padicCompletedMultiplicativePrimitivePointUnitAction_hasEval
          p u⁻¹ n)
        hpoint)
      (padicCompletedMultiplicativeUnitEndomorphism p u)
  calc
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (r x)
        (padicCompletedUnitFrobeniusIntegerEquiv_hasEval
          p n u⁻¹ x hx)
        (u : (padicLocalField p).valuationSubring) =
      padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePointUnitAction p u⁻¹ n)
        (padicCompletedMultiplicativePrimitivePointUnitAction_hasEval
          p u⁻¹ n)
        (u : (padicLocalField p).valuationSubring) := by
      simpa only [padicCompletedMultiplicativeUnitEndomorphism,
        padicCompletedMultiplicativeScalarEndomorphismValue] using
        htransport
    _ = x := by
      simpa only [x, hx,
        padicCompletedMultiplicativePrimitivePointUnitAction,
        padicCompletedMultiplicativeUnitEndomorphism,
        padicCompletedMultiplicativeScalarEndomorphismValue] using
        (padicCompletedMultiplicativeScalarEndomorphismValue_unit_after_inverse
          p n
          (padicCompletedMultiplicativePrimitivePoint p n)
          (padicCompletedMultiplicativePrimitivePoint_hasEval p n) u)

/-- The inverse-unit diagonal completed Frobenius fixes the genuine
changed-uniformizer theta value in the completed-level valuation ring. -/
theorem
    padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobeniusInteger
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
        (padicChangedUniformizerThetaValue p u n) =
      padicChangedUniformizerThetaValue p u n := by
  let r :=
    padicCompletedUnitFrobeniusIntegerEquiv p n u⁻¹
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  let rx := r x
  let hrx :=
    padicCompletedUnitFrobeniusIntegerEquiv_hasEval
      p n u⁻¹ x hx
  let U := padicCompletedMultiplicativeUnitEndomorphism p u
  let xBack :=
    padicCompletedLevelPowerSeriesEval p n rx hrx U
  let hxBack :=
    padicCompletedLevelPowerSeriesEval_hasEval p n rx hrx U
      (padicCompletedMultiplicativeUnitEndomorphism_hasSubst p u)
  let Θ := padicChangedUniformizerIntertwiner p u
  have hsemi :=
    padicCompletedUnitFrobeniusIntegerEquiv_evaluation
      p n u⁻¹ x hx Θ
  have hfrobenius :=
    padicChangedUniformizerIntertwiner_frobenius_evaluation
      p u n rx hrx
  have hpoint : xBack = x := by
    change
      padicCompletedMultiplicativeScalarEndomorphismValue p n rx hrx
          (u : (padicLocalField p).valuationSubring) =
        x
    simpa only [r, x, hx, rx, hrx] using
      (padicCompletedDiagonalFrobenius_multiplicativeUnitAction p u n)
  have hevaluation :
      padicCompletedLevelPowerSeriesEval p n xBack hxBack Θ =
        padicCompletedLevelPowerSeriesEval p n x hx Θ :=
    DFunLike.congr_fun
      (padicCompletedThetaFixedEvaluation_eq_of_point_eq
        p n xBack x hxBack hx hpoint) Θ
  change
    r (padicCompletedLevelPowerSeriesEval p n x hx Θ) =
      padicCompletedLevelPowerSeriesEval p n x hx Θ
  calc
    _ =
        padicCompletedLevelPowerSeriesEval p n rx hrx
          (PowerSeries.map WittVector.frobenius Θ) := by
      simpa only [r, x, hx, rx, hrx, Θ] using hsemi
    _ = padicCompletedLevelPowerSeriesEval p n xBack hxBack Θ := by
      simpa only [xBack, hxBack, U, Θ] using hfrobenius
    _ = padicCompletedLevelPowerSeriesEval p n x hx Θ :=
      hevaluation

/-- The inverse-unit diagonal completed Frobenius field automorphism fixes
the genuine changed-uniformizer theta value. -/
theorem
    padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
        ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) =
      ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n) := by
  simpa only [padicCompletedUnitFrobeniusIntegerEquiv_coe] using
    congrArg
      (fun z : (padicCompletedLevelCompleteDVF p n).valuationSubring =>
        (z : padicCompletedLevelField p n))
      (padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobeniusInteger
        p u n)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedChangedUniformizerFixedField
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The changed p-adic Lubin--Tate level as a completed Frobenius fixed field

The completed Frobenius lift whose action on the standard primitive point is
indexed by `u⁻¹` is an actual `ℚ_[p]`-automorphism.  Its fixed field is
exactly the finite changed-uniformizer Lubin--Tate level generated by the
genuine theta value.

The key reverse inclusion is coefficient descent in the theta power basis:
fixedness makes every completed-unramified coefficient Frobenius-fixed, and
the fixed-field theorem for Witt Frobenius puts that coefficient in
`ℚ_[p]`.  The final norm formula is therefore transported from the actual
finite changed level, with no comparison hypothesis.
-/

noncomputable section

open scoped Polynomial

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp

/-- The inverse-unit completed Frobenius lift, regarded as an actual
automorphism over `ℚ_[p]`. -/
noncomputable def padicCompletedChangedUniformizerFrobeniusAlgEquiv
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedLevelField p n ≃ₐ[ℚ_[p]]
      padicCompletedLevelField p n :=
  AlgEquiv.ofRingEquiv (f := padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹) (by
    intro b
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          (algebraMap (padicCompletedUnramifiedField p)
            (padicCompletedLevelField p n)
            (algebraMap ℚ_[p]
              (padicCompletedUnramifiedField p) b)) =
        algebraMap (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n)
          (algebraMap ℚ_[p]
            (padicCompletedUnramifiedField p) b)
    rw [padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
      (padicCompletedUnramifiedFrobenius p).commutes])

/-- The underlying action of the changed-uniformizer Frobenius
automorphism is the actual completed inverse-unit lift. -/
@[simp]
theorem padicCompletedChangedUniformizerFrobeniusAlgEquiv_apply
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedLevelField p n) :
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n x =
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹ x :=
  rfl

/-- The cyclic subgroup generated by the completed changed-uniformizer
Frobenius automorphism. -/
noncomputable def padicCompletedChangedUniformizerFrobeniusSubgroup
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Subgroup
      (padicCompletedLevelField p n ≃ₐ[ℚ_[p]]
        padicCompletedLevelField p n) :=
  Subgroup.zpowers
    (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n)

/-- The field fixed by the actual inverse-unit completed Frobenius lift. -/
noncomputable def padicCompletedChangedUniformizerFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IntermediateField ℚ_[p] (padicCompletedLevelField p n) :=
  IntermediateField.fixedField
    (padicCompletedChangedUniformizerFrobeniusSubgroup p u n)

/-- The genuine theta value belongs to the completed Frobenius fixed field. -/
theorem padicChangedUniformizerThetaValue_mem_completedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) ∈
      padicCompletedChangedUniformizerFixedField p u n := by
  rw [padicCompletedChangedUniformizerFixedField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hfixed :
      (((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)) ∈
        MulAction.fixedBy
          (padicCompletedLevelField p n)
          (padicCompletedChangedUniformizerFrobeniusAlgEquiv
            p u n) := by
    rw [MulAction.mem_fixedBy]
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
              padicCompletedLevelField p n) =
        _
    exact
      padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
        p u n
  exact MulAction.mem_fixedBy_zpow hfixed j

/-- The completed changed-level embedding is pointwise fixed by the
inverse-unit Frobenius lift. -/
theorem padicChangedUniformizerLevelEmbedding_mem_completedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x :
      standardLubinTateChangedLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u n) :
    padicChangedUniformizerLevelEmbedding p u n x ∈
      padicCompletedChangedUniformizerFixedField p u n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let L := standardLubinTateLevelField hπ n
  let E := padicCompletedLevelField p n
  let ι : L →ₐ[ℚ_[p]] E :=
    padicChangedUniformizerLevelEmbedding p u n
  let δ : E ≃ₐ[ℚ_[p]] E :=
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
  have hintertwine : δ.toAlgHom.comp ι = ι := by
    apply (standardLubinTateLevelPowerBasis hπ n).algHom_ext
    change
      δ (ι (standardLubinTateLevelPowerBasis hπ n).gen) =
        ι (standardLubinTateLevelPowerBasis hπ n).gen
    rw [show
      ι (standardLubinTateLevelPowerBasis hπ n).gen =
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) by
          exact padicChangedUniformizerLevelEmbedding_apply_gen p u n]
    exact
      padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
        p u n
  rw [padicCompletedChangedUniformizerFixedField,
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
  have hfixed :
      ι x ∈ MulAction.fixedBy E δ := by
    rw [MulAction.mem_fixedBy]
    exact DFunLike.congr_fun hintertwine x
  exact MulAction.mem_fixedBy_zpow hfixed j

/-- The finite changed Lubin--Tate level embedded directly into the
completed Frobenius fixed field. -/
noncomputable def padicChangedUniformizerLevelToCompletedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u n
      →ₐ[ℚ_[p]]
        padicCompletedChangedUniformizerFixedField p u n :=
  (padicChangedUniformizerLevelEmbedding p u n).codRestrict
    (padicCompletedChangedUniformizerFixedField p u n).toSubalgebra
    (padicChangedUniformizerLevelEmbedding_mem_completedFixedField
      p u n)

/-- The fixed-field embedding sends the finite changed-level generator to
the genuine theta value. -/
@[simp]
theorem padicChangedUniformizerLevelToCompletedFixedField_apply_gen
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    let hπ :=
      standardLubinTateChangedUniformizer_isUniformizer
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u
    padicChangedUniformizerLevelToCompletedFixedField p u n
        (standardLubinTateLevelPowerBasis hπ n).gen =
      ⟨((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n),
        padicChangedUniformizerThetaValue_mem_completedFixedField
          p u n⟩ := by
  apply Subtype.ext
  exact padicChangedUniformizerLevelEmbedding_apply_gen p u n

/-- A Frobenius-fixed element of the completed level belongs to the
`ℚ_[p]`-field generated by the theta value. -/
theorem padicCompletedChangedUniformizerFrobenius_fixed_mem_adjoin_theta
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ)
    (x : padicCompletedLevelField p n)
    (hx :
      padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n x = x) :
    x ∈ IntermediateField.adjoin ℚ_[p]
      ({((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n)} :
        Set (padicCompletedLevelField p n)) := by
  let A := padicCompletedUnramifiedField p
  let E := padicCompletedLevelField p n
  let φ := padicCompletedUnramifiedFrobenius p
  let δ :=
    padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n
  let y : E :=
    ((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) : E)
  let pb : PowerBasis A E :=
    padicChangedUniformizerThetaPowerBasis p u n
  let S : IntermediateField ℚ_[p] E :=
    IntermediateField.adjoin ℚ_[p] ({y} : Set E)
  have hδCoeff (c : A) :
      δ (algebraMap A E c) =
        algebraMap A E (φ c) := by
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          (algebraMap A E c) =
        algebraMap A E
          (padicCompletedUnramifiedFrobenius p c)
    exact
      padicCompletedUnitFrobeniusLiftEquiv_algebraMap p n u⁻¹ c
  have hδY : δ y = y := by
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) : E) =
        _
    exact
      padicCompletedChangedUniformizerThetaValue_fixed_by_diagonalFrobenius
        p u n
  have hδBasis (i : Fin pb.dim) :
      δ (pb.basis i) = pb.basis i := by
    rw [pb.coe_basis, map_pow, show pb.gen = y by
      exact padicChangedUniformizerThetaPowerBasis_gen p u n, hδY]
  have hsemisum :
      (∑ i : Fin pb.dim, φ (pb.basis.repr x i) • pb.basis i) =
        x := by
    calc
      (∑ i : Fin pb.dim, φ (pb.basis.repr x i) • pb.basis i) =
          δ (∑ i : Fin pb.dim,
            pb.basis.repr x i • pb.basis i) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          hδCoeff, hδBasis]
      _ = δ x := by rw [pb.basis.sum_repr]
      _ = x := hx
  have hcoeff (i : Fin pb.dim) :
      φ (pb.basis.repr x i) = pb.basis.repr x i := by
    have hrepr := congrArg pb.basis.repr hsemisum
    have hi := congrArg (fun c ↦ c i) hrepr
    simp only [map_sum, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single', mul_one] at hi
    rw [Finsupp.finsetSum_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa only [Finsupp.single_eq_same] using hi
    · intro j hj hji
      exact Finsupp.single_eq_of_ne hji.symm
    · simp
  change x ∈ S
  rw [← pb.basis.sum_repr x]
  apply S.sum_mem
  intro i hi
  rw [pb.coe_basis, Algebra.smul_def]
  apply S.mul_mem
  · obtain ⟨c, hc⟩ :=
      (padicCompletedUnramifiedFrobenius_fixed_iff
        p (pb.basis.repr x i)).1 (hcoeff i)
    change algebraMap A E (pb.basis.repr x i) ∈ S
    rw [← hc, ← IsScalarTower.algebraMap_apply ℚ_[p] A E]
    exact S.algebraMap_mem c
  · have hgen : pb.gen ∈ S := by
      rw [show pb.gen = y by
        exact padicChangedUniformizerThetaPowerBasis_gen p u n]
      exact IntermediateField.mem_adjoin_simple_self ℚ_[p] y
    simpa using S.pow_mem hgen i.val

/-- The completed inverse-unit Frobenius fixed field is exactly the
`ℚ_[p]`-field generated by the theta value. -/
theorem padicCompletedChangedUniformizerFixedField_eq_adjoin_theta
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerFixedField p u n =
      IntermediateField.adjoin ℚ_[p]
        ({((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n)} :
          Set (padicCompletedLevelField p n)) := by
  apply le_antisymm
  · intro x hx
    apply
      padicCompletedChangedUniformizerFrobenius_fixed_mem_adjoin_theta
        p u n x
    change x ∈ IntermediateField.fixedField
      (padicCompletedChangedUniformizerFrobeniusSubgroup p u n) at hx
    exact
      (IntermediateField.mem_fixedField_iff
        (H := padicCompletedChangedUniformizerFrobeniusSubgroup
          p u n) x).1 hx
        (padicCompletedChangedUniformizerFrobeniusAlgEquiv p u n)
        (Subgroup.mem_zpowers _)
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact
      padicChangedUniformizerThetaValue_mem_completedFixedField p u n

/-- The theta value is integral over `ℚ_[p]`. -/
theorem padicChangedUniformizerThetaValue_isIntegral_padicBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsIntegral ℚ_[p]
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u
  refine
    ⟨standardLubinTatePrimitivePolynomialOverField
        (padicLocalField p) πu n,
      standardLubinTatePrimitivePolynomialOverField_monic
        (padicLocalField p) πu n, ?_⟩
  rw [← Polynomial.eval_map]
  exact padicChangedUniformizerThetaValue_field_isRoot p u n

/-- Over `ℚ_[p]`, the theta value has the actual changed Lubin--Tate
primitive polynomial as its minimal polynomial. -/
theorem padicChangedUniformizerThetaValue_minpoly_padicBase
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    minpoly ℚ_[p]
        ((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) =
      standardLubinTatePrimitivePolynomialOverField
        (padicLocalField p)
        (standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let P :=
    standardLubinTatePrimitivePolynomialOverField
      (padicLocalField p)
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n
  have hroot :
      Polynomial.aeval
          ((padicChangedUniformizerThetaValue p u n :
            (padicCompletedLevelCompleteDVF p n).valuationSubring) :
              padicCompletedLevelField p n) P =
        0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact padicChangedUniformizerThetaValue_field_isRoot p u n
  have hmin :=
    minpoly.eq_of_irreducible
      (standardLubinTatePrimitivePolynomialOverField_irreducible
        hπ n) hroot
  rw [(standardLubinTatePrimitivePolynomialOverField_monic
    (padicLocalField p)
    (standardLubinTateChangedUniformizer
      (padicLocalField p)
      (padicIntEquivValuationSubring p (p : ℤ_[p])) u) n).leadingCoeff,
    inv_one, Polynomial.C_1, mul_one] at hmin
  exact hmin.symm

noncomputable local instance
    padicCompletedChangedUniformizerFixedFieldAlgebra
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Algebra ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  Subalgebra.algebra
    (padicCompletedChangedUniformizerFixedField p u n).toSubalgebra

noncomputable local instance
    padicCompletedChangedUniformizerFixedFieldSMul
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    SMul ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  @Algebra.toSMul _ _ _ _
    (padicCompletedChangedUniformizerFixedFieldAlgebra p u n)

noncomputable local instance
    padicCompletedChangedUniformizerFixedFieldModule
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Module ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
  @Algebra.toModule _ _ _ _
    (padicCompletedChangedUniformizerFixedFieldAlgebra p u n)

/-- The completed changed-uniformizer fixed field has degree
`(p - 1) * p ^ n` over `ℚ_[p]`. -/
theorem padicCompletedChangedUniformizerFixedField_finrank
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Module.finrank ℚ_[p]
        (padicCompletedChangedUniformizerFixedField p u n) =
      (p - 1) * p ^ n := by
  let y : padicCompletedLevelField p n :=
    ((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n)
  let S := IntermediateField.adjoin ℚ_[p] ({y} :
    Set (padicCompletedLevelField p n))
  let SAlgebra : Algebra ℚ_[p] S :=
    Subalgebra.algebra S.toSubalgebra
  let SSMul : SMul ℚ_[p] S :=
    @Algebra.toSMul _ _ _ _ SAlgebra
  let SModule : Module ℚ_[p] S :=
    @Algebra.toModule _ _ _ _ SAlgebra
  have hfield :
      padicCompletedChangedUniformizerFixedField p u n = S :=
    padicCompletedChangedUniformizerFixedField_eq_adjoin_theta p u n
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  calc
    Module.finrank ℚ_[p]
        (padicCompletedChangedUniformizerFixedField p u n) =
      Module.finrank ℚ_[p] S :=
        (IntermediateField.equivOfEq hfield).toLinearEquiv.finrank_eq
    _ = (p - 1) * p ^ n := by
      dsimp only [S, y]
      rw [IntermediateField.adjoin.finrank
          (padicChangedUniformizerThetaValue_isIntegral_padicBase
            p u n),
        padicChangedUniformizerThetaValue_minpoly_padicBase,
        standardLubinTatePrimitivePolynomialOverField_natDegree,
        hcard]

/-- The actual finite changed Lubin--Tate level is algebraically equivalent
to the completed inverse-unit Frobenius fixed field. -/
noncomputable def padicChangedUniformizerLevelEquivCompletedFixedField
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) u n
      ≃ₐ[ℚ_[p]]
        padicCompletedChangedUniformizerFixedField p u n := by
  let hπ :=
    standardLubinTateChangedUniformizer_isUniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u
  let f :=
    padicChangedUniformizerLevelToCompletedFixedField p u n
  letI : FiniteDimensional ℚ_[p]
      (standardLubinTateLevelField hπ n) :=
    standardLubinTateLevelField_finiteDimensional hπ n
  letI : FiniteDimensional ℚ_[p]
      (padicCompletedChangedUniformizerFixedField p u n) :=
    FiniteDimensional.of_finrank_pos (by
      rw [padicCompletedChangedUniformizerFixedField_finrank]
      exact Nat.mul_pos
        (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
        (Nat.pow_pos (Fact.out : p.Prime).pos))
  apply AlgEquiv.ofBijective f
  refine ⟨f.injective, ?_⟩
  have hcard :
      Nat.card (padicLocalField p).residueField = p := by
    simpa [padicLocalField] using
      padicCompleteDVF_residueField_card p
  have hdim :
      Module.finrank ℚ_[p]
          (standardLubinTateLevelField hπ n) =
        Module.finrank ℚ_[p]
          (padicCompletedChangedUniformizerFixedField p u n) := by
    rw [standardLubinTateLevelField_finrank,
      padicCompletedChangedUniformizerFixedField_finrank, hcard]
  exact
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := f.toLinearMap) hdim).mp f.injective

/-- The fixed-field equivalence sends the changed finite-level generator
to the genuine theta value. -/
@[simp]
theorem
    padicChangedUniformizerLevelEquivCompletedFixedField_apply_generator
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicChangedUniformizerLevelEquivCompletedFixedField p u n
        (standardLubinTateChangedLevelGenerator
          (padicMultiplicativeLubinTateSeries_isUniformizer p) u n) =
      ⟨((padicChangedUniformizerThetaValue p u n :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n),
        padicChangedUniformizerThetaValue_mem_completedFixedField
          p u n⟩ := by
  simp only [padicChangedUniformizerLevelEquivCompletedFixedField]
  exact
    padicChangedUniformizerLevelToCompletedFixedField_apply_gen p u n

/-- The theta value, regarded as an element of the completed Frobenius
fixed field. -/
noncomputable def padicCompletedChangedUniformizerPrimeElement
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerFixedField p u n :=
  ⟨((padicChangedUniformizerThetaValue p u n :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n),
    padicChangedUniformizerThetaValue_mem_completedFixedField
      p u n⟩

/-- The fixed-field prime element is the image of the changed finite-level
generator. -/
theorem
    padicCompletedChangedUniformizerPrimeElement_eq_equiv_generator
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedChangedUniformizerPrimeElement p u n =
      padicChangedUniformizerLevelEquivCompletedFixedField p u n
        (standardLubinTateChangedLevelGenerator
          (padicMultiplicativeLubinTateSeries_isUniformizer p) u n) := by
  rw [
    padicChangedUniformizerLevelEquivCompletedFixedField_apply_generator]
  rfl

/-- The completed changed-uniformizer norm formula:
`N(-theta) = u * p`. -/
theorem padicCompletedChangedUniformizer_norm_neg_primeElement
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    Algebra.norm ℚ_[p]
        (-padicCompletedChangedUniformizerPrimeElement p u n) =
      (standardLubinTateChangedUniformizer
        (padicLocalField p)
        (padicIntEquivValuationSubring p (p : ℤ_[p])) u :
          ℚ_[p]) := by
  rw [
    padicCompletedChangedUniformizerPrimeElement_eq_equiv_generator,
    ← map_neg, Algebra.norm_eq_of_algEquiv]
  exact
    standardLubinTateChanged_norm_neg_levelGenerator
      (padicMultiplicativeLubinTateSeries_isUniformizer p) u n

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedPrimitiveUniformizer
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The completed p-adic primitive point is a uniformizer

The primitive multiplicative Lubin--Tate polynomial remains Eisenstein over
the completed-unramified valuation ring.  This file uses that actual
Eisenstein equation and the fundamental ramification identity to prove that
the chosen completed primitive point has normalized additive valuation one.
Consequently it is a genuine uniformizer of the completed level.
-/

noncomputable section

open scoped Polynomial Topology

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

 noncomputable local instance
    padicCompletedPrimitiveUniformizerTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

 noncomputable local instance
    padicCompletedPrimitiveUniformizerTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    padicCompletedPrimitiveUniformizerTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

private theorem completedPolynomial_eval₂_mem_ideal_of_coeff_mem
    {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (I : Ideal S) (P : Polynomial R) (z : S)
    (hcoeff : ∀ i, f (P.coeff i) ∈ I) :
    P.eval₂ f z ∈ I := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_right (z ^ i) I (hcoeff i)

private theorem
    padicCompletedPrimitiveRootInteger_addVal_and_ramificationIndex
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicCompletedPrimitiveRootInteger p n) = 1 ∧
      ramificationIndex
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF =
        degree
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF := by
  let A := padicCompletedUnramifiedField p
  let E := padicCompletedLevelField p n
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let Q := padicCompletedPrimitivePolynomialInteger p n
  let d := (p - 1) * p ^ n
  let e := ramificationIndex base.toDVF target.toDVF
  let f := residueDegree base.toDVF target.toDVF
  let 𝔭 := base.maximalIdeal
  let 𝔓 := target.maximalIdeal
  let j := integerMap base.toDVF target.toDVF
  let root := padicCompletedPrimitiveRootInteger p n
  let R := Q - Polynomial.X ^ d
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let πA : base.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p π
  let : IsScalarTower base.valuationSubring
      target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hdne : d ≠ 0 := Nat.ne_of_gt hdpos
  have hQnatDegree : Q.natDegree = d := by
    simpa only [Q, d] using
      padicCompletedPrimitivePolynomialInteger_natDegree p n
  have hQmonic : Q.Monic := by
    simpa only [Q] using
      padicCompletedPrimitivePolynomialInteger_monic p n
  have hQeisenstein : Q.IsEisensteinAt 𝔭 := by
    simpa only [Q, 𝔭, base] using
      padicCompletedPrimitivePolynomialInteger_isEisensteinAt p n
  have hdegree : degree base.toDVF target.toDVF = d := by
    change Module.finrank A E = d
    calc
      Module.finrank A E =
          (padicCompletedPrimitivePowerBasis p n).dim :=
        PowerBasis.finrank (padicCompletedPrimitivePowerBasis p n)
      _ =
          (minpoly A
            (padicCompletedPrimitivePowerBasis p n).gen).natDegree :=
        (padicCompletedPrimitivePowerBasis p n).natDegree_minpoly.symm
      _ =
          (padicCompletedPrimitivePolynomial p n).natDegree := by
        rw [padicCompletedPrimitivePowerBasis_gen,
          padicCompletedPrimitiveRoot_minpoly]
      _ = d := by
        simpa only [d] using
          padicCompletedPrimitivePolynomial_natDegree p n
  have hfund : d = e * f := by
    calc
      d = degree base.toDVF target.toDVF := hdegree.symm
      _ = e * f := by
        simpa only [e, f] using
          degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable
            base target
  have he_ne : e ≠ 0 := by
    intro he
    apply hdne
    rw [hfund, he, zero_mul]
  have hf_ne : f ≠ 0 := by
    intro hf
    apply hdne
    rw [hfund, hf, mul_zero]
  have hele : e ≤ d := by
    rw [hfund]
    exact Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hf_ne)
  have hRcoeff (i : ℕ) : R.coeff i ∈ 𝔭 := by
    rcases lt_trichotomy i d with hi | hi | hi
    · have hQi : Q.coeff i ∈ 𝔭 := by
        apply hQeisenstein.mem
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_lt hi), sub_zero]
      exact hQi
    · subst i
      have hQd : Q.coeff d = 1 := by
        rw [← hQnatDegree]
        exact hQmonic.coeff_natDegree
      change (Q - Polynomial.X ^ d).coeff d ∈ 𝔭
      rw [Polynomial.coeff_sub, hQd, Polynomial.coeff_X_pow,
        ite_eq_left rfl, sub_self]
      exact 𝔭.zero_mem
    · have hQi : Q.coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, hQi, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_gt hi), sub_zero]
      exact 𝔭.zero_mem
  have hR_eval_mem_map :
      R.eval₂ j root ∈ Ideal.map j 𝔭 :=
    completedPolynomial_eval₂_mem_ideal_of_coeff_mem
      j (Ideal.map j 𝔭) R root
      (fun i => Ideal.mem_map_of_mem j (hRcoeff i))
  have hmap :
      Ideal.map j 𝔭 = 𝔓 ^ e := by
    simpa only [j, 𝔭, 𝔓, e] using
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
  have hR_eval_mem_pow : R.eval₂ j root ∈ 𝔓 ^ e := by
    rw [← hmap]
    exact hR_eval_mem_map
  have hroot : Q.eval₂ j root = 0 := by
    simpa only [Polynomial.aeval_def, Q, j, root, base, target,
      integerMap] using
      padicCompletedPrimitiveRootInteger_aeval p n
  have hQdecomp : Q = Polynomial.X ^ d + R := by
    calc
      Q = (Q - Polynomial.X ^ d) + Polynomial.X ^ d :=
        (sub_add_cancel Q (Polynomial.X ^ d)).symm
      _ = Polynomial.X ^ d + R := by rw [add_comm]
  have hrootDecomp : root ^ d + R.eval₂ j root = 0 := by
    rw [hQdecomp, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X] at hroot
    exact hroot
  have hrootMem : root ∈ 𝔓 := by
    simpa only [root, 𝔓, target] using
      padicCompletedPrimitiveRootInteger_mem_maximalIdeal p n
  have hdivCoeff (i : ℕ) : R.divX.coeff i ∈ 𝔭 := by
    rw [Polynomial.coeff_divX]
    exact hRcoeff (i + 1)
  let tail := R.divX.eval₂ j root
  have htail_mem_map : tail ∈ Ideal.map j 𝔭 :=
    completedPolynomial_eval₂_mem_ideal_of_coeff_mem
      j (Ideal.map j 𝔭) R.divX root
      (fun i => Ideal.mem_map_of_mem j (hdivCoeff i))
  have htail_mem_pow : tail ∈ 𝔓 ^ e := by
    rw [← hmap]
    exact htail_mem_map
  have hrootTailMem : root * tail ∈ 𝔓 ^ (e + 1) := by
    rw [pow_succ]
    have hmul : tail * root ∈ 𝔓 ^ e * 𝔓 :=
      Ideal.mul_mem_mul htail_mem_pow hrootMem
    rwa [mul_comm tail root] at hmul
  have hRcoeffZero : R.coeff 0 = πA := by
    change
      (padicCompletedPrimitivePolynomialInteger p n -
        Polynomial.X ^ d).coeff 0 = πA
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right hdne.symm, sub_zero,
      padicCompletedPrimitivePolynomialInteger, Polynomial.coeff_map]
    exact congrArg (padicCompletedUnramifiedIntegerMap p)
      (standardLubinTatePrimitivePolynomial_coeff_zero (padicLocalField p) π n)
  have hπA :
      base.valuation.IsUniformizer
        (πA : padicCompletedUnramifiedField p) := by
    simpa only [base, π, πA] using
      padicCompletedUnramifiedIntegerMap_isUniformizer p
  have hπAIrreducible : Irreducible πA := by
    exact
      (IsDiscreteValuationRing.irreducible_iff_uniformizer πA).2
        (base.maximalIdeal_eq_span_uniformizer hπA)
  have hconst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) = (e : ℕ∞) := by
    rw [hRcoeffZero,
      addVal_integerMap_eq_ramificationIndex_nsmul base target πA,
      IsDiscreteValuationRing.addVal_uniformizer hπAIrreducible]
    simp only [e, nsmul_eq_mul, mul_one]
  have hR_eval :
      R.eval₂ j root = j (R.coeff 0) + root * tail := by
    have h :=
      congrArg (Polynomial.eval₂ j root)
        (Polynomial.X_mul_divX_add R)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    calc
      R.eval₂ j root = root * tail + j (R.coeff 0) := by
        simpa only [tail] using h.symm
      _ = j (R.coeff 0) + root * tail := add_comm _ _
  have htailVal :
      ((e + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (root * tail) :=
    (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
      (root * tail) (e + 1)).1 hrootTailMem
  have heCastLt :
      (e : ℕ∞) <
        IsDiscreteValuationRing.addVal target.valuationSubring
          (root * tail) := by
    exact
      (show (e : ℕ∞) < ((e + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.lt_succ_self e).trans_le htailVal
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (root * tail) := by
    rw [hconst]
    exact ne_of_lt heCastLt
  have hRval :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j root) = (e : ℕ∞) := by
    rw [hR_eval,
      (IsDiscreteValuationRing.addVal
        target.valuationSubring).map_add_of_distinct_val hdistinct,
      hconst, min_eq_left]
    exact heCastLt.le
  have hpowEq : root ^ d = -(R.eval₂ j root) :=
    eq_neg_of_add_eq_zero_left hrootDecomp
  have hmul :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring root =
        (e : ℕ∞) := by
    calc
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring root =
          d • IsDiscreteValuationRing.addVal
            target.valuationSubring root := by rw [nsmul_eq_mul]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (root ^ d) := by
        symm
        exact IsDiscreteValuationRing.addVal_pow root d
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (-(R.eval₂ j root)) := by rw [hpowEq]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j root) :=
        (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg _
      _ = (e : ℕ∞) := hRval
  have honele :
      1 ≤ IsDiscreteValuationRing.addVal
        target.valuationSubring root := by
    simpa using
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        root 1).1
        (by simpa only [pow_one] using hrootMem)
  have hdcoe : (d : ℕ∞) ≠ 0 := by
    exact_mod_cast hdne
  have hmul_le :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring root ≤
        (d : ℕ∞) * 1 := by
    rw [hmul]
    have hcast : (e : ℕ∞) ≤ (d : ℕ∞) := by
      exact_mod_cast hele
    simpa using hcast
  have hvle :
      IsDiscreteValuationRing.addVal target.valuationSubring root ≤ 1 :=
    (ENat.mul_le_mul_left_iff hdcoe (ENat.natCast_ne_top d)).1 hmul_le
  have hrootVal :
      IsDiscreteValuationRing.addVal target.valuationSubring root = 1 :=
    le_antisymm hvle honele
  have hed : e = d := by
    rw [hrootVal, mul_one] at hmul
    exact_mod_cast hmul.symm
  have heramDegree :
      ramificationIndex
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF =
        degree
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF := by
    simpa only [base, target, e] using hed.trans hdegree.symm
  exact ⟨hrootVal, heramDegree⟩

/-- The chosen completed primitive point has normalized additive valuation
one in the completed-level valuation ring. -/
theorem padicCompletedPrimitiveRootInteger_addVal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicCompletedPrimitiveRootInteger p n) = 1 :=
  (padicCompletedPrimitiveRootInteger_addVal_and_ramificationIndex
    p n).1

/-- The completed multiplicative Lubin--Tate level is totally ramified over
the completed-unramified coefficient field. -/
theorem padicCompletedLevel_ramificationIndex_eq_degree
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ramificationIndex
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF =
      degree
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF :=
  (padicCompletedPrimitiveRootInteger_addVal_and_ramificationIndex
    p n).2

/-- The completed primitive point is irreducible in the completed-level
valuation ring. -/
  theorem padicCompletedPrimitiveRootInteger_irreducible
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Irreducible (padicCompletedPrimitiveRootInteger p n) := by
  let target := padicCompletedLevelCompleteDVF p n
  let root := padicCompletedPrimitiveRootInteger p n
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  have hval :
      IsDiscreteValuationRing.addVal target.valuationSubring root =
        IsDiscreteValuationRing.addVal target.valuationSubring ϖ := by
    rw [padicCompletedPrimitiveRootInteger_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hϖ]
  exact
    ((IsDiscreteValuationRing.addVal_eq_iff_associated root ϖ).1
      hval).symm.irreducible hϖ

/-- The chosen completed primitive point is a genuine uniformizer of the
completed level. -/
theorem padicCompletedPrimitiveRoot_isUniformizer
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuation.IsUniformizer
      (padicCompletedPrimitiveRootInteger p n :
        padicCompletedLevelField p n) := by
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (padicCompletedLevelCompleteDVF p n).valuation)
    (padicCompletedPrimitiveRootInteger_irreducible p n).maximalIdeal_eq

private theorem
    padicChangedUniformizerThetaValue_addVal_and_ramificationIndex
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicChangedUniformizerThetaValue p u n) = 1 ∧
      ramificationIndex
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF =
        (p - 1) * p ^ n := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let Q := padicChangedCompletedPrimitivePolynomialInteger p u n
  let d := (p - 1) * p ^ n
  let e := ramificationIndex base.toDVF target.toDVF
  let 𝔭 := base.maximalIdeal
  let 𝔓 := target.maximalIdeal
  let j := integerMap base.toDVF target.toDVF
  let θ := padicChangedUniformizerThetaValue p u n
  let R := Q - Polynomial.X ^ d
  let π := padicIntEquivValuationSubring p (p : ℤ_[p])
  let πu :=
    standardLubinTateChangedUniformizer
      (padicLocalField p) π u
  let πuA : base.valuationSubring :=
    padicCompletedUnramifiedIntegerMap p πu
  let : IsScalarTower base.valuationSubring
      target.valuationSubring (padicCompletedLevelField p n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hdpos : 0 < d := by
    dsimp [d]
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
      (Nat.pow_pos (Fact.out : p.Prime).pos)
  have hdne : d ≠ 0 := Nat.ne_of_gt hdpos
  have hQnatDegree : Q.natDegree = d := by
    simpa only [Q, d] using
      padicChangedCompletedPrimitivePolynomialInteger_natDegree p u n
  have hQmonic : Q.Monic := by
    simpa only [Q] using
      padicChangedCompletedPrimitivePolynomialInteger_monic p u n
  have hQeisenstein : Q.IsEisensteinAt 𝔭 := by
    simpa only [Q, 𝔭, base] using
      padicChangedCompletedPrimitivePolynomialInteger_isEisensteinAt
        p u n
  have hdegree :
      degree base.toDVF target.toDVF = d := by
    let pb := padicCompletedPrimitivePowerBasis p n
    change Module.finrank
      (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) = d
    calc
      Module.finrank
          (padicCompletedUnramifiedField p)
          (padicCompletedLevelField p n) =
          pb.dim :=
        PowerBasis.finrank pb
      _ =
          (minpoly (padicCompletedUnramifiedField p) pb.gen).natDegree :=
        pb.natDegree_minpoly.symm
      _ =
          (padicCompletedPrimitivePolynomial p n).natDegree := by
        rw [padicCompletedPrimitivePowerBasis_gen,
          padicCompletedPrimitiveRoot_minpoly]
      _ = d := by
        simpa only [d] using
          padicCompletedPrimitivePolynomial_natDegree p n
  have hed : e = d := by
    calc
      e =
          degree
            (padicCompletedUnramifiedCompleteDVF p).toDVF
            (padicCompletedLevelCompleteDVF p n).toDVF := by
        simpa only [e, base, target] using
          padicCompletedLevel_ramificationIndex_eq_degree p n
      _ = d := by simpa only [base, target] using hdegree
  have hRcoeff (i : ℕ) : R.coeff i ∈ 𝔭 := by
    rcases lt_trichotomy i d with hi | hi | hi
    · have hQi : Q.coeff i ∈ 𝔭 := by
        apply hQeisenstein.mem
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_lt hi), sub_zero]
      exact hQi
    · subst i
      have hQd : Q.coeff d = 1 := by
        rw [← hQnatDegree]
        exact hQmonic.coeff_natDegree
      change (Q - Polynomial.X ^ d).coeff d ∈ 𝔭
      rw [Polynomial.coeff_sub, hQd, Polynomial.coeff_X_pow,
        ite_eq_left rfl, sub_self]
      exact 𝔭.zero_mem
    · have hQi : Q.coeff i = 0 := by
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rwa [hQnatDegree]
      change (Q - Polynomial.X ^ d).coeff i ∈ 𝔭
      rw [Polynomial.coeff_sub, hQi, Polynomial.coeff_X_pow,
        ite_eq_right (ne_of_gt hi), sub_zero]
      exact 𝔭.zero_mem
  have hmap :
      Ideal.map j 𝔭 = 𝔓 ^ e := by
    simpa only [j, 𝔭, 𝔓, e] using
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex
        base target
  have hθmem : θ ∈ 𝔓 := by
    have hadic : IsAdic 𝔓 := rfl
    have h𝔓nhds :
        ((𝔓 : Ideal target.valuationSubring) :
          Set target.valuationSubring) ∈
            𝓝 (0 : target.valuationSubring) := by
      simpa only [pow_one] using
        (hadic.hasBasis_nhds_zero.mem_of_mem (i := 1) trivial)
    have hThetaEval :=
      padicChangedUniformizerThetaValue_hasEval p u n
    obtain ⟨m, hm⟩ :=
      hThetaEval.exists_pow_mem_of_mem_nhds h𝔓nhds
    exact
      (IsLocalRing.maximalIdeal.isMaximal
        target.valuationSubring).isPrime.mem_of_pow_mem m hm
  have hcomp :
      j.comp (padicCompletedUnramifiedIntegerMap p) =
        padicCompletedLevelPadicIntegerCoefficientHom p n := by
    ext z
    rw [RingHom.comp_apply, integerMap_apply,
      padicCompletedUnramifiedIntegerMap_coe,
      padicCompletedLevelPadicIntegerCoefficientHom_coe]
    rfl
  have hroot : Q.eval₂ j θ = 0 := by
    have h :=
      padicChangedUniformizerThetaValue_isRoot p u n
    rw [Polynomial.IsRoot, Polynomial.eval_map] at h
    change
      Polynomial.eval₂ j θ
          ((standardLubinTatePrimitivePolynomial
            (padicLocalField p) πu n).map
              (padicCompletedUnramifiedIntegerMap p)) =
        0
    rw [Polynomial.eval₂_map, hcomp]
    simpa only [πu] using h
  have hQdecomp : Q = Polynomial.X ^ d + R := by
    calc
      Q = (Q - Polynomial.X ^ d) + Polynomial.X ^ d :=
        (sub_add_cancel Q (Polynomial.X ^ d)).symm
      _ = Polynomial.X ^ d + R := by rw [add_comm]
  have hrootDecomp : θ ^ d + R.eval₂ j θ = 0 := by
    rw [hQdecomp, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_X] at hroot
    exact hroot
  have hdivCoeff (i : ℕ) : R.divX.coeff i ∈ 𝔭 := by
    rw [Polynomial.coeff_divX]
    exact hRcoeff (i + 1)
  let tail := R.divX.eval₂ j θ
  have htail_mem_map : tail ∈ Ideal.map j 𝔭 :=
    completedPolynomial_eval₂_mem_ideal_of_coeff_mem
      j (Ideal.map j 𝔭) R.divX θ
      (fun i => Ideal.mem_map_of_mem j (hdivCoeff i))
  have htail_mem_pow : tail ∈ 𝔓 ^ e := by
    rw [← hmap]
    exact htail_mem_map
  have hθtail_mem : θ * tail ∈ 𝔓 ^ (e + 1) := by
    rw [pow_succ]
    have hmul : tail * θ ∈ 𝔓 ^ e * 𝔓 :=
      Ideal.mul_mem_mul htail_mem_pow hθmem
    rwa [mul_comm tail θ] at hmul
  have hRcoeffZero : R.coeff 0 = πuA := by
    change
      (padicChangedCompletedPrimitivePolynomialInteger p u n -
        Polynomial.X ^ d).coeff 0 = πuA
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right hdne.symm, sub_zero,
      padicChangedCompletedPrimitivePolynomialInteger, Polynomial.coeff_map]
    exact congrArg (padicCompletedUnramifiedIntegerMap p)
      (standardLubinTatePrimitivePolynomial_coeff_zero
        (padicLocalField p) πu n)
  have hπuA :
      base.valuation.IsUniformizer
        (πuA : padicCompletedUnramifiedField p) := by
    simpa only [base, π, πu, πuA] using
      padicChangedCompletedUniformizer_isUniformizer p u
  have hπuAIrreducible : Irreducible πuA := by
    exact
      (IsDiscreteValuationRing.irreducible_iff_uniformizer πuA).2
        (base.maximalIdeal_eq_span_uniformizer hπuA)
  have hconst :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) = (e : ℕ∞) := by
    rw [hRcoeffZero,
      addVal_integerMap_eq_ramificationIndex_nsmul base target πuA,
      IsDiscreteValuationRing.addVal_uniformizer hπuAIrreducible]
    simp only [e, nsmul_eq_mul, mul_one]
  have hR_eval :
      R.eval₂ j θ = j (R.coeff 0) + θ * tail := by
    have h :=
      congrArg (Polynomial.eval₂ j θ)
        (Polynomial.X_mul_divX_add R)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C] at h
    calc
      R.eval₂ j θ = θ * tail + j (R.coeff 0) := by
        simpa only [tail] using h.symm
      _ = j (R.coeff 0) + θ * tail := add_comm _ _
  have htailVal :
      ((e + 1 : ℕ) : ℕ∞) ≤
        IsDiscreteValuationRing.addVal target.valuationSubring
          (θ * tail) :=
    (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
      (θ * tail) (e + 1)).1 hθtail_mem
  have heCastLt :
      (e : ℕ∞) <
        IsDiscreteValuationRing.addVal target.valuationSubring
          (θ * tail) := by
    exact
      (show (e : ℕ∞) < ((e + 1 : ℕ) : ℕ∞) by
        exact_mod_cast Nat.lt_succ_self e).trans_le htailVal
  have hdistinct :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (j (R.coeff 0)) ≠
        IsDiscreteValuationRing.addVal target.valuationSubring
          (θ * tail) := by
    rw [hconst]
    exact ne_of_lt heCastLt
  have hRval :
      IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j θ) = (e : ℕ∞) := by
    rw [hR_eval,
      (IsDiscreteValuationRing.addVal
        target.valuationSubring).map_add_of_distinct_val hdistinct,
      hconst, min_eq_left]
    exact heCastLt.le
  have hpowEq : θ ^ d = -(R.eval₂ j θ) :=
    eq_neg_of_add_eq_zero_left hrootDecomp
  have hmul :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring θ =
        (e : ℕ∞) := by
    calc
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring θ =
          d • IsDiscreteValuationRing.addVal
            target.valuationSubring θ := by rw [nsmul_eq_mul]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (θ ^ d) := by
        symm
        exact IsDiscreteValuationRing.addVal_pow θ d
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (-(R.eval₂ j θ)) := by rw [hpowEq]
      _ = IsDiscreteValuationRing.addVal target.valuationSubring
          (R.eval₂ j θ) :=
        (IsDiscreteValuationRing.addVal target.valuationSubring).map_neg _
      _ = (e : ℕ∞) := hRval
  have honele :
      1 ≤ IsDiscreteValuationRing.addVal
        target.valuationSubring θ := by
    simpa using
      (IsDiscreteValuationRing.mem_maximalIdeal_pow_iff_addVal_ge
        θ 1).1
        (by simpa only [pow_one] using hθmem)
  have hdcoe : (d : ℕ∞) ≠ 0 := by
    exact_mod_cast hdne
  have hmul_le :
      (d : ℕ∞) *
          IsDiscreteValuationRing.addVal target.valuationSubring θ ≤
        (d : ℕ∞) * 1 := by
    rw [hmul, hed, mul_one]
  have hvle :
      IsDiscreteValuationRing.addVal target.valuationSubring θ ≤ 1 :=
    (ENat.mul_le_mul_left_iff hdcoe (ENat.natCast_ne_top d)).1 hmul_le
  have hθval :
      IsDiscreteValuationRing.addVal target.valuationSubring θ = 1 :=
    le_antisymm hvle honele
  exact ⟨hθval, hed⟩

/-- The genuine changed-uniformizer theta point has normalized additive
valuation one in the completed standard level. -/
theorem padicChangedUniformizerThetaValue_addVal
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    IsDiscreteValuationRing.addVal
        (padicCompletedLevelCompleteDVF p n).valuationSubring
        (padicChangedUniformizerThetaValue p u n) = 1 :=
  (padicChangedUniformizerThetaValue_addVal_and_ramificationIndex
    p u n).1

/-- The genuine changed-uniformizer theta point is a uniformizer of the
completed standard level. -/
theorem padicChangedUniformizerThetaValue_isUniformizer
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuation.IsUniformizer
      ((padicChangedUniformizerThetaValue p u n :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
          padicCompletedLevelField p n) := by
  let target := padicCompletedLevelCompleteDVF p n
  let θ := padicChangedUniformizerThetaValue p u n
  obtain ⟨ϖ, hϖ⟩ :=
    IsDiscreteValuationRing.exists_irreducible target.valuationSubring
  have hval :
      IsDiscreteValuationRing.addVal target.valuationSubring θ =
        IsDiscreteValuationRing.addVal target.valuationSubring ϖ := by
    rw [padicChangedUniformizerThetaValue_addVal,
      IsDiscreteValuationRing.addVal_uniformizer hϖ]
  have hθirreducible : Irreducible θ :=
    ((IsDiscreteValuationRing.addVal_eq_iff_associated θ ϖ).1
      hval).symm.irreducible hϖ
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := target.valuation) hθirreducible.maximalIdeal_eq

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedResidueFrobenius
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Residue Frobenius on completed p-adic Lubin--Tate levels

The completed multiplicative Lubin--Tate level is totally ramified over its
completed-unramified coefficient field.  Hence the canonical residue map is
an isomorphism.  Under this identification, every unit-indexed completed
Frobenius lift induces the arithmetic Frobenius `x ↦ x ^ p` on the residue
field.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ResidueField
open ValuationTheory.DiscreteValuationField.ValuedExtension

/-- The completed multiplicative level has residue degree one over the
completed-unramified coefficient field. -/
theorem padicCompletedLevel_residueDegree_eq_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    residueDegree
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF = 1 := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedLevelField p n
  let : IsScalarTower base.valuationSubring
      target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact
    (residueDegree_eq_one_iff_ramificationIndex_eq_degree_of_finite_separable
      base target).2
      (by
        simpa only [base, target] using
          padicCompletedLevel_ramificationIndex_eq_degree p n)

/-- The target residue field has linear rank one over the
completed-unramified residue field. -/
theorem padicCompletedLevel_residueField_finrank_eq_one
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Module.finrank
        (padicCompletedUnramifiedCompleteDVF p).residueField
        (padicCompletedLevelCompleteDVF p n).residueField = 1 := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let E := padicCompletedLevelField p n
  let : IsScalarTower base.valuationSubring
      target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : target.maximalIdeal.LiesOver base.maximalIdeal :=
    maximalIdeal_liesOver base target
  have hfinrank :
      residueDegree base.toDVF target.toDVF =
        Module.finrank base.residueField target.residueField := by
    rw [residueDegree_eq_finrank_quotient base target]
    rfl
  change Module.finrank base.residueField target.residueField = 1
  calc
    Module.finrank base.residueField target.residueField =
        residueDegree base.toDVF target.toDVF :=
      hfinrank.symm
    _ = 1 := by
      simpa only [base, target] using
        padicCompletedLevel_residueDegree_eq_one p n

/-- The canonical residue map from the completed-unramified coefficient
field onto the completed level is surjective. -/
theorem padicCompletedLevel_residueMap_surjective
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective
      (residueMap
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF) := by
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  have hbijective :
      Function.Bijective
        (algebraMap base.residueField target.residueField) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).1
      (by
        simpa only [base, target] using
          padicCompletedLevel_residueField_finrank_eq_one p n)
  exact hbijective.2

/-- The canonical residue-field equivalence from the completed-unramified
coefficient field to a completed multiplicative level. -/
noncomputable def padicCompletedLevelResidueFieldEquiv
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedUnramifiedCompleteDVF p).residueField ≃+*
      (padicCompletedLevelCompleteDVF p n).residueField :=
  residueFieldEquivOfSurjective
    (padicCompletedUnramifiedCompleteDVF p).toDVF
    (padicCompletedLevelCompleteDVF p n).toDVF
    (padicCompletedLevel_residueMap_surjective p n)

/-- The completed-level residue equivalence evaluates by the canonical
residue map. -/
@[simp]
theorem padicCompletedLevelResidueFieldEquiv_apply
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedUnramifiedCompleteDVF p).residueField) :
    padicCompletedLevelResidueFieldEquiv p n x =
      residueMap
        (padicCompletedUnramifiedCompleteDVF p).toDVF
        (padicCompletedLevelCompleteDVF p n).toDVF x :=
  rfl

/-- On integral representatives, the completed-level residue equivalence is
the residue of the canonical valuation-ring inclusion. -/
@[simp]
theorem padicCompletedLevelResidueFieldEquiv_apply_residue
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : (padicCompletedUnramifiedCompleteDVF p).valuationSubring) :
    padicCompletedLevelResidueFieldEquiv p n
        ((padicCompletedUnramifiedCompleteDVF p).residueMap a) =
      (padicCompletedLevelCompleteDVF p n).residueMap
        (integerMap
          (padicCompletedUnramifiedCompleteDVF p).toDVF
          (padicCompletedLevelCompleteDVF p n).toDVF a) := by
  exact
    residueFieldEquivOfSurjective_apply_residue
      (padicCompletedUnramifiedCompleteDVF p).toDVF
      (padicCompletedLevelCompleteDVF p n).toDVF
      (padicCompletedLevel_residueMap_surjective p n) a

private theorem
    padicCompletedUnramifiedWitt_residue_frobenius_eq_pow
    (p : ℕ) [Fact p.Prime]
    (a : padicCompletedUnramifiedWittRing p) :
    IsLocalRing.residue (padicCompletedUnramifiedWittRing p)
        (WittVector.frobenius a) =
      IsLocalRing.residue (padicCompletedUnramifiedWittRing p) a ^ p := by
  calc
    IsLocalRing.residue (padicCompletedUnramifiedWittRing p)
        (WittVector.frobenius a) =
        IsLocalRing.residue (padicCompletedUnramifiedWittRing p)
          (a ^ p) := by
      rw [residue_eq_residue_iff_sub_mem_maximalIdeal,
        padicCompletedUnramifiedWittRing_maximalIdeal,
        ← WittVector.ker_constantCoeff]
      change
        WittVector.constantCoeff
          (WittVector.frobenius a - a ^ p) = 0
      rw [map_sub, map_pow, WittVector.constantCoeff_apply,
        WittVector.coeff_frobenius_charP]
      exact sub_self _
    _ =
        IsLocalRing.residue (padicCompletedUnramifiedWittRing p) a ^ p := by
      rw [map_pow]

/-- The actual residue action induced by every unit-indexed completed
Frobenius lift is the arithmetic Frobenius `x ↦ x ^ p`. -/
theorem
    padicCompletedUnitFrobeniusIntegerEquiv_residue_apply_eq_pow
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (LocalFieldTheory.DiscreteValuationField.Examples.Qp.padicLocalField
      p).valuationSubringˣ)
    (x : (padicCompletedLevelCompleteDVF p n).residueField) :
    IsLocalRing.ResidueField.mapEquiv
        (padicCompletedUnitFrobeniusIntegerEquiv p n u) x =
      x ^ p := by
  let W := padicCompletedUnramifiedWittRing p
  let base := padicCompletedUnramifiedCompleteDVF p
  let target := padicCompletedLevelCompleteDVF p n
  let wittIntegerEquiv : W ≃+* base.valuationSubring :=
    padicCompletedUnramifiedWittRingEquivValuationSubring p
  let coefficientResidueEquiv :
      IsLocalRing.ResidueField W ≃+* target.residueField :=
    (IsLocalRing.ResidueField.mapEquiv wittIntegerEquiv).trans
      (padicCompletedLevelResidueFieldEquiv p n)
  have hcoefficient (a : W) :
      coefficientResidueEquiv (IsLocalRing.residue W a) =
        target.residueMap
          (padicCompletedLevelWittCoefficientHom p n a) := by
    simp only [coefficientResidueEquiv, RingEquiv.trans_apply,
      IsLocalRing.ResidueField.mapEquiv_apply]
    rfl
  obtain ⟨z, rfl⟩ := coefficientResidueEquiv.surjective x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  calc
    IsLocalRing.ResidueField.mapEquiv
        (padicCompletedUnitFrobeniusIntegerEquiv p n u)
        (coefficientResidueEquiv (IsLocalRing.residue W a)) =
        target.residueMap
          (padicCompletedUnitFrobeniusIntegerEquiv p n u
            (padicCompletedLevelWittCoefficientHom p n a)) := by
      rw [hcoefficient]
      rfl
    _ =
        target.residueMap
          (padicCompletedLevelWittCoefficientHom p n
            (WittVector.frobenius a)) := by
      rw [padicCompletedUnitFrobeniusIntegerEquiv_wittCoefficientHom]
    _ =
        coefficientResidueEquiv
          (IsLocalRing.residue W (WittVector.frobenius a)) :=
      (hcoefficient (WittVector.frobenius a)).symm
    _ =
        coefficientResidueEquiv
          (IsLocalRing.residue W a ^ p) := by
      rw [padicCompletedUnramifiedWitt_residue_frobenius_eq_pow]
    _ = coefficientResidueEquiv (IsLocalRing.residue W a) ^ p := by
      rw [map_pow]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.CompletedStandardLevelTransport
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Transporting a finite p-adic Lubin--Tate level to the completed level

The ordinary standard Lubin--Tate level embeds in the completed level by
sending its primitive generator to the chosen completed primitive point.
This file proves that the embedding also preserves the integral analytic
action.  In particular, the direct completed action of a p-adic unit is
the image of the finite action with the *same* unit-parameter class.

This fixes the parameter orientation before the completed Frobenius is
used in the changed-uniformizer norm argument.
-/

noncomputable section

open scoped PowerSeries

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

 noncomputable local instance
    padicStandardLevelTransportCoefficientUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicLocalField p).valuationSubring :=
  ⊥

 noncomputable local instance
    padicStandardLevelTransportCoefficientTopologicalSpace
    (p : ℕ) [Fact p.Prime] :
    TopologicalSpace (padicLocalField p).valuationSubring :=
  ⊥

 noncomputable local instance (priority := 50)
    padicStandardLevelTransportWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

 noncomputable local instance
    padicStandardLevelTransportSourceWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring where
  i :=
    (standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
    ).maximalIdeal

 noncomputable local instance
    padicStandardLevelTransportTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

 noncomputable local instance
    padicStandardLevelTransportSourceCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring := by
  let source :=
    standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
  have hadic : IsAdic source.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp source.isAdicComplete).1

 noncomputable local instance
    padicStandardLevelTransportSourceT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring := by
  let source :=
    standardLubinTateLevelCompleteDVF
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
  have hadic : IsAdic source.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp source.isAdicComplete).2

 noncomputable local instance
    padicStandardLevelTransportTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

 noncomputable local instance
    padicStandardLevelTransportTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

/-- The standard finite-level embedding restricted to the actual valuation
rings. -/
noncomputable def padicStandardLevelIntegerEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let source := standardLubinTateLevelCompleteDVF hπ n
  let A := padicCompletedUnramifiedCompleteDVF p
  let E := padicCompletedLevelField p n
  let target := padicCompletedLevelCompleteDVF p n
  let ι : L →ₐ[ℚ_[p]] E := padicStandardLevelEmbedding p n
  letI : F.valuation.HasExtension source.valuation :=
    standardLubinTateLevelCompleteDVF_hasExtension
      (F := padicLocalField p)
      (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n
  letI : Algebra F.valuationSubring source.valuationSubring :=
    Valuation.HasExtension.instAlgebra_valuationSubring
      (padicLocalField p).valuation
      (standardLubinTateLevelCompleteDVF
        (F := padicLocalField p)
        (π := padicIntEquivValuationSubring p (p : ℤ_[p])) hπ n).valuation
  letI : IsScalarTower F.valuationSubring source.valuationSubring L :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsIntegralClosure
      source.valuationSubring F.valuationSubring L :=
    standardLubinTateLevelCompleteDVF_isIntegralClosure hπ n
  letI : IsScalarTower A.valuationSubring target.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsIntegralClosure
      target.valuationSubring A.valuationSubring E :=
    padicCompletedLevelCompleteDVF_isIntegralClosure p n
  let f : source.valuationSubring →+* E :=
    ι.toRingHom.comp source.valuation.valuationSubring.subtype
  apply RingHom.codRestrict f target.valuation.valuationSubring
  intro x
  have hxIntegral :
      IsIntegral F.valuationSubring (x.val : L) :=
    (IsIntegralClosure.isIntegral_iff
      (A := source.valuationSubring)
      (R := F.valuationSubring)
      (B := L)).2 ⟨x, rfl⟩
  have hcomp :
      (algebraMap A.valuationSubring E).comp
          (padicCompletedUnramifiedIntegerMap p) =
        ι.toRingHom.comp (algebraMap F.valuationSubring L) := by
    ext a
    simp only [RingHom.comp_apply]
    change
      algebraMap (padicCompletedUnramifiedField p) E
          ((padicCompletedUnramifiedIntegerMap p a :
            A.valuationSubring) :
              padicCompletedUnramifiedField p) =
        ι (algebraMap ℚ_[p] L (a : ℚ_[p]))
    rw [padicCompletedUnramifiedIntegerMap_coe]
    calc
      algebraMap (padicCompletedUnramifiedField p) E
          (algebraMap ℚ_[p]
            (padicCompletedUnramifiedField p) (a : ℚ_[p])) =
          algebraMap ℚ_[p] E (a : ℚ_[p]) :=
        (IsScalarTower.algebraMap_apply ℚ_[p]
          (padicCompletedUnramifiedField p) E (a : ℚ_[p])).symm
      _ = ι (algebraMap ℚ_[p] L (a : ℚ_[p])) :=
        (ι.commutes (a : ℚ_[p])).symm
  have hxMappedIntegral :
      IsIntegral A.valuationSubring (ι (x.val : L)) :=
    IsIntegral.map_of_comp_eq
      (padicCompletedUnramifiedIntegerMap p)
      ι.toRingHom hcomp hxIntegral
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := target.valuationSubring)
        (R := A.valuationSubring)
        (B := E)).1 hxMappedIntegral with
    ⟨z, hz⟩
  change target.valuation (ι (x.val : L)) ≤ 1
  rw [← hz]
  exact z.property

/-- Coercing the integral standard-level embedding to the completed field
recovers the field embedding. -/
@[simp]
theorem padicStandardLevelIntegerEmbedding_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring) :
    ((padicStandardLevelIntegerEmbedding p n x :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        padicStandardLevelEmbedding p n
          (x.val :
            standardLubinTateLevelField
              (padicMultiplicativeLubinTateSeries_isUniformizer p) n) := by
  rfl

/-- The integral embedding sends the finite primitive point to the chosen
completed primitive point. -/
@[simp]
theorem padicStandardLevelIntegerEmbedding_apply_primitivePoint
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    padicStandardLevelIntegerEmbedding p n
        (standardLubinTatePrimitivePointInteger hπ n) =
      padicCompletedPrimitiveRootInteger p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  apply Subtype.ext
  rw [padicStandardLevelIntegerEmbedding_coe,
    padicCompletedPrimitiveRootInteger_coe]
  have hpoint := congrArg (padicStandardLevelEmbedding p n)
    (standardLubinTatePrimitivePointInteger_coe
      (F := padicLocalField p) hπ n)
  exact hpoint.trans (padicStandardLevelEmbedding_apply_gen p n)

/-- The integral standard-level embedding is continuous for the two
maximal-ideal adic topologies. -/
theorem padicStandardLevelIntegerEmbedding_continuous
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Continuous (padicStandardLevelIntegerEmbedding p n) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let source := standardLubinTateLevelCompleteDVF hπ n
  let target := padicCompletedLevelCompleteDVF p n
  let f : source.valuationSubring →+* target.valuationSubring :=
    padicStandardLevelIntegerEmbedding p n
  have hmap :
      Ideal.map f source.maximalIdeal ≤ target.maximalIdeal := by
    rw [source.maximalIdeal_eq_span_uniformizer
      (standardLubinTatePrimitivePoint_isUniformizer hπ n),
      Ideal.map_span, Set.image_singleton, Ideal.span_le]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    change
      padicStandardLevelIntegerEmbedding p n
          (standardLubinTatePrimitivePointInteger hπ n) ∈
        target.maximalIdeal
    rw [padicStandardLevelIntegerEmbedding_apply_primitivePoint]
    exact padicCompletedPrimitiveRootInteger_mem_maximalIdeal p n
  exact
    (WithIdeal.uniformContinuous_of_map_le (f := f) hmap).continuous

/-- The integral embedding commutes with the canonical maps of p-adic
integer coefficients. -/
theorem padicStandardLevelIntegerEmbedding_comp_coefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    (padicStandardLevelIntegerEmbedding p n).comp
        (standardLubinTateLevelCoefficientHom hπ n) =
      padicCompletedLevelPadicIntegerCoefficientHom p n := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let E := padicCompletedLevelField p n
  ext a
  simp only [RingHom.comp_apply,
    padicStandardLevelIntegerEmbedding_coe,
    padicCompletedLevelPadicIntegerCoefficientHom_coe]
  change
    padicStandardLevelEmbedding p n
        (algebraMap ℚ_[p] L (a : ℚ_[p])) =
      algebraMap (padicCompletedUnramifiedField p) E
        (algebraMap ℚ_[p]
          (padicCompletedUnramifiedField p) (a : ℚ_[p]))
  rw [(padicStandardLevelEmbedding p n).commutes,
    ← IsScalarTower.algebraMap_apply ℚ_[p]
      (padicCompletedUnramifiedField p) E]

/-- Evaluation after extending p-adic coefficients to the completed Witt
ring is evaluation through the direct p-adic coefficient map. -/
theorem padicCompletedLevelPowerSeriesEval_map_padicCoefficients
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicLocalField p).valuationSubring) :
    padicCompletedLevelPowerSeriesEval p n x hx
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p) f) =
      PowerSeries.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x f := by
  have hpadic :
      Continuous (padicCompletedLevelPadicIntegerCoefficientHom p n) :=
    continuous_of_discreteTopology
  rw [padicCompletedLevelPowerSeriesEval,
    PowerSeries.coe_eval₂Hom,
    PowerSeries.eval₂_eq_tsum
      (padicCompletedLevelWittCoefficientHom_continuous p n) hx,
    PowerSeries.eval₂_eq_tsum hpadic hx]
  apply tsum_congr
  intro d
  rw [PowerSeries.coeff_map]
  rfl

/-- Analytic evaluation in the finite standard level commutes with its
integral embedding into the completed level. -/
theorem padicStandardLevelIntegerEmbedding_powerSeriesEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x :
      (standardLubinTateLevelCompleteDVF
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      ).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (f : PowerSeries (padicLocalField p).valuationSubring) :
    padicStandardLevelIntegerEmbedding p n
        (standardLubinTateLevelPowerSeriesEval
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          n x hx f) =
      padicCompletedLevelPowerSeriesEval p n
        (padicStandardLevelIntegerEmbedding p n x)
        (hx.map (padicStandardLevelIntegerEmbedding_continuous p n))
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p) f) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let j := padicStandardLevelIntegerEmbedding p n
  have hraw :=
    congrFun
      (PowerSeries.comp_eval₂
        (φ := standardLubinTateLevelCoefficientHom hπ n)
        continuous_of_discreteTopology hx
        (padicStandardLevelIntegerEmbedding_continuous p n)) f
  have htransport :
      j
          (PowerSeries.eval₂
            (standardLubinTateLevelCoefficientHom hπ n) x f) =
        PowerSeries.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (j x) f := by
    rw [← padicStandardLevelIntegerEmbedding_comp_coefficientHom p n]
    simpa only [Function.comp_apply] using hraw
  calc
    j
        (standardLubinTateLevelPowerSeriesEval hπ n x hx f) =
        PowerSeries.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (j x) f := by
      simpa only [standardLubinTateLevelPowerSeriesEval,
        PowerSeries.coe_eval₂Hom] using htransport
    _ =
        padicCompletedLevelPowerSeriesEval p n (j x)
          (hx.map (padicStandardLevelIntegerEmbedding_continuous p n))
          (PowerSeries.map
            (padicValuationSubringToCompletedUnramifiedWittRing p) f) :=
      (padicCompletedLevelPowerSeriesEval_map_padicCoefficients
        p n (j x)
        (hx.map (padicStandardLevelIntegerEmbedding_continuous p n))
        f).symm

/-- The integral embedding carries the finite analytic unit action to the
direct completed analytic unit action with the same unit. -/
@[simp]
theorem
    padicStandardLevelIntegerEmbedding_apply_primitivePointUnitAction
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    padicStandardLevelIntegerEmbedding p n
        (standardLubinTatePrimitivePointIntegerAction hπ n u) =
      padicCompletedStandardPrimitivePointUnitAction p n u := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  have h :=
    padicStandardLevelIntegerEmbedding_powerSeriesEval p n
      (standardLubinTatePrimitivePointInteger hπ n)
      (standardLubinTatePrimitivePointInteger_hasEval hπ n)
      (standardLubinTateEndomorphism hπ
        (u : (padicLocalField p).valuationSubring))
  simpa only [
    standardLubinTatePrimitivePointIntegerAction,
    standardLubinTateEndomorphismValue,
    standardLubinTateEndomorphismEvalAt,
    padicCompletedStandardPrimitivePointUnitAction,
    padicCompletedStandardScalarEndomorphismValue,
    padicCompletedStandardScalarEndomorphism,
    padicStandardLevelIntegerEmbedding_apply_primitivePoint] using h

/-- At the finite p-adic level, the parameter class of a unit realizes
exactly its direct analytic action. -/
theorem padicStandardUnitParameterLevelRoot_class
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    let F := padicLocalField p
    let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
    standardLubinTateUnitParameterLevelRoot F hπ n
        (standardLubinTateUnitParameterClass F n u) =
      standardLubinTatePrimitiveLevelAction hπ n u := by
  let F := padicLocalField p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  apply Subtype.ext
  exact (standardLubinTateUnitParameterLevelRoot_coe F hπ n
    (standardLubinTateUnitParameterClass F n u)).trans
      ((standardLubinTateUnitParameterRoot_class F hπ n u).trans
        (standardLubinTatePrimitiveLevelAction_coe
          (F := F) hπ n u).symm)

/-- The direct completed unit action is the completed realization of the
same finite unit-parameter class. -/
@[simp]
theorem
    padicCompletedStandardPrimitivePointUnitAction_eq_unitParameterRoot
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ) :
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        padicCompletedUnitParameterRoot p n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let source := standardLubinTateLevelCompleteDVF hπ n
  calc
    ((padicCompletedStandardPrimitivePointUnitAction p n u :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        ((padicStandardLevelIntegerEmbedding p n
            (standardLubinTatePrimitivePointIntegerAction hπ n u) :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
            padicCompletedLevelField p n) := by
      rw [
        padicStandardLevelIntegerEmbedding_apply_primitivePointUnitAction]
    _ =
        padicStandardLevelEmbedding p n
          ((standardLubinTatePrimitivePointIntegerAction hπ n u :
            source.valuationSubring).val :
              standardLubinTateLevelField hπ n) := by
      rw [padicStandardLevelIntegerEmbedding_coe]
    _ =
        padicStandardLevelEmbedding p n
          (standardLubinTateUnitParameterLevelRoot
            (padicLocalField p) hπ n
            (standardLubinTateUnitParameterClass
              (padicLocalField p) n u)) := by
      congr 1
      change
        standardLubinTatePrimitiveLevelAction hπ n u =
          standardLubinTateUnitParameterLevelRoot
            (padicLocalField p) hπ n
            (standardLubinTateUnitParameterClass
              (padicLocalField p) n u)
      exact (padicStandardUnitParameterLevelRoot_class p n u).symm
    _ =
        padicCompletedUnitParameterRoot p n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) :=
      rfl

/-- The completed unit-indexed Frobenius lift restricts to the finite
standard-level automorphism with the same unit-parameter class. -/
theorem padicCompletedUnitFrobeniusLiftEquiv_standardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    padicCompletedUnitFrobeniusLiftEquiv p n u
        (padicStandardLevelEmbedding p n x) =
      padicStandardLevelEmbedding p n
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let L := standardLubinTateLevelField hπ n
  let E := padicCompletedLevelField p n
  let ι : L →ₐ[ℚ_[p]] E := padicStandardLevelEmbedding p n
  let δ : E →ₐ[ℚ_[p]] E :=
    { toRingHom :=
        (padicCompletedUnitFrobeniusLiftEquiv p n u).toRingHom
      commutes' := by
        intro b
        change
          padicCompletedUnitFrobeniusLiftEquiv p n u
              (algebraMap (padicCompletedUnramifiedField p) E
                (algebraMap ℚ_[p]
                  (padicCompletedUnramifiedField p) b)) =
            algebraMap (padicCompletedUnramifiedField p) E
              (algebraMap ℚ_[p]
                (padicCompletedUnramifiedField p) b)
        rw [padicCompletedUnitFrobeniusLiftEquiv_algebraMap,
          (padicCompletedUnramifiedFrobenius p).commutes] }
  let σ : L ≃ₐ[ℚ_[p]] L :=
    standardLubinTateUnitParameterAlgEquiv
      (padicLocalField p) hπ n
      (standardLubinTateUnitParameterClass
        (padicLocalField p) n u)
  have hintertwine : δ.comp ι = ι.comp σ.toAlgHom := by
    apply (standardLubinTateLevelPowerBasis hπ n).algHom_ext
    change
      padicCompletedUnitFrobeniusLiftEquiv p n u
          (padicStandardLevelEmbedding p n
            (standardLubinTateLevelPowerBasis hπ n).gen) =
        padicStandardLevelEmbedding p n
          (standardLubinTateUnitParameterAlgEquiv
            (padicLocalField p) hπ n
            (standardLubinTateUnitParameterClass
              (padicLocalField p) n u)
            (standardLubinTateLevelPowerBasis hπ n).gen)
    rw [padicStandardLevelEmbedding_apply_gen,
      padicCompletedUnitFrobeniusLiftEquiv_primitiveRoot]
    have hgen := congrArg (padicStandardLevelEmbedding p n)
      (standardLubinTateUnitParameterAlgEquiv_apply_gen
        (padicLocalField p) hπ n
        (standardLubinTateUnitParameterClass (padicLocalField p) n u))
    exact (padicCompletedStandardPrimitivePointUnitAction_eq_unitParameterRoot
      p n u).trans hgen.symm
  exact DFunLike.congr_fun hintertwine x

/-- The inverse completed unit-indexed Frobenius lift restricts to the
inverse finite unit-parameter automorphism. -/
theorem padicCompletedUnitFrobeniusLiftEquiv_symm_standardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u).symm
        (padicStandardLevelEmbedding p n x) =
      padicStandardLevelEmbedding p n
        ((standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u)).symm x) := by
  apply (padicCompletedUnitFrobeniusLiftEquiv p n u).injective
  rw [
    (padicCompletedUnitFrobeniusLiftEquiv p n u).apply_symm_apply,
    padicCompletedUnitFrobeniusLiftEquiv_standardLevelEmbedding,
    (standardLubinTateUnitParameterAlgEquiv
      (padicLocalField p)
      (padicMultiplicativeLubinTateSeries_isUniformizer p) n
      (standardLubinTateUnitParameterClass
        (padicLocalField p) n u)).apply_symm_apply]

/-- With the inverse unit as Frobenius-lift parameter, the inverse completed
lift acts on the standard finite level by the direct unit parameter.  This is
the orientation used by the actual local Artin map after changed-uniformizer
descent. -/
theorem
    padicCompletedInverseUnitFrobeniusLiftEquiv_standardLevelEmbedding
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    (x :
      standardLubinTateLevelField
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n) :
    (padicCompletedUnitFrobeniusLiftEquiv p n u⁻¹).symm
        (padicStandardLevelEmbedding p n x) =
      padicStandardLevelEmbedding p n
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u) x) := by
  rw [
    padicCompletedUnitFrobeniusLiftEquiv_symm_standardLevelEmbedding]
  have hclass :
      standardLubinTateUnitParameterClass
          (padicLocalField p) n u⁻¹ =
        (standardLubinTateUnitParameterClass
          (padicLocalField p) n u)⁻¹ :=
    (standardLubinTateUnitParameterClass
      (padicLocalField p) n).map_inv u
  have hparameter :
      standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u⁻¹) =
        (standardLubinTateUnitParameterAlgEquiv
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u))⁻¹ := by
    change
      standardLubinTateUnitParameterEquivGal
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u⁻¹) =
        (standardLubinTateUnitParameterEquivGal
          (padicLocalField p)
          (padicMultiplicativeLubinTateSeries_isUniformizer p) n
          (standardLubinTateUnitParameterClass
            (padicLocalField p) n u))⁻¹
    rw [hclass,
      (standardLubinTateUnitParameterEquivGal
        (padicLocalField p)
        (padicMultiplicativeLubinTateSeries_isUniformizer p) n).map_inv]
  rw [hparameter]
  rfl

end LubinTate

end

end
