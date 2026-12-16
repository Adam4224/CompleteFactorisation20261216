-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0094
public import Mathlib.RingTheory.AdicCompletion.Topology
public import DZ436.P0102
public import DZ436.P0088
public import DZ436.P0097
public import DZ436.P0079

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.CompletedCoefficientEvaluation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Coefficient maps and analytic evaluation on completed p-adic levels

This module equips completed Lubin--Tate levels with the direct p-adic
coefficient maps used by polynomial and power-series evaluation.  It also
establishes the exact completed primitive-point torsion relations and the
general injectivity criterion for evaluation with unit linear coefficient.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

/-- The discrete Witt-vector coefficient uniformity used for completed evaluation. -/
noncomputable local instance (priority := 50)
    padicCompletedMultiplicativeWittUniformSpace
    (p : ℕ) [Fact p.Prime] :
    UniformSpace (padicCompletedUnramifiedWittRing p) :=
  ⊥

/-- The maximal-ideal adic structure on a completed Lubin--Tate level. -/
noncomputable local instance
    padicCompletedMultiplicativeTargetWithIdeal
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    WithIdeal
      (padicCompletedLevelCompleteDVF p n).valuationSubring where
  i := (padicCompletedLevelCompleteDVF p n).maximalIdeal

/-- Completeness of the completed-level valuation ring for its adic topology. -/
noncomputable local instance
    padicCompletedMultiplicativeTargetCompleteSpace
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    CompleteSpace
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).1

/-- Separatedness of the completed-level valuation ring for its adic topology. -/
noncomputable local instance
    padicCompletedMultiplicativeTargetT2Space
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    T2Space
      (padicCompletedLevelCompleteDVF p n).valuationSubring := by
  let target := padicCompletedLevelCompleteDVF p n
  have hadic : IsAdic target.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp target.isAdicComplete).2

/-- The completed Lubin--Tate level as an algebra over the original p-adic
base field, through the completed unramified coefficient field. -/
noncomputable instance padicCompletedLevelField_padicAlgebra
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Algebra ℚ_[p] (padicCompletedLevelField p n) :=
  ((algebraMap (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)).comp
    (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))).toAlgebra

instance padicCompletedLevelField_padicScalarTower
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsScalarTower ℚ_[p] (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The canonical coefficient map from the p-adic valuation ring directly
into the field underlying a completed Lubin--Tate level. -/
noncomputable def padicCompletedLevelPadicFieldCoefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicLocalField p).valuationSubring →+*
      padicCompletedLevelField p n :=
  ((algebraMap (padicCompletedUnramifiedField p)
      (padicCompletedLevelField p n)).comp
    (algebraMap ℚ_[p] (padicCompletedUnramifiedField p))).comp
      (algebraMap (padicLocalField p).valuationSubring ℚ_[p])

/-- The same p-adic coefficient map with codomain restricted to the
valuation ring of the completed level. -/
noncomputable def padicCompletedLevelPadicIntegerCoefficientHom
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicLocalField p).valuationSubring →+*
      (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  (padicCompletedLevelWittCoefficientHom p n).comp
    (padicValuationSubringToCompletedUnramifiedWittRing p)

/-- Coercing the integral p-adic coefficient map to the completed-level
field gives the canonical field-valued coefficient map. -/
@[simp]
theorem padicCompletedLevelPadicIntegerCoefficientHom_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : (padicLocalField p).valuationSubring) :
    ((padicCompletedLevelPadicIntegerCoefficientHom p n a :
        (padicCompletedLevelCompleteDVF p n).valuationSubring) :
      padicCompletedLevelField p n) =
        padicCompletedLevelPadicFieldCoefficientHom p n a := by
  rw [padicCompletedLevelPadicIntegerCoefficientHom,
    RingHom.comp_apply,
    padicCompletedLevelWittCoefficientHom_apply]
  change
    algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (algebraMap (padicCompletedUnramifiedWittRing p)
          (padicCompletedUnramifiedField p)
          (padicValuationSubringToCompletedUnramifiedWittRing p a)) =
      padicCompletedLevelPadicFieldCoefficientHom p n a
  let z : ℤ_[p] := (padicIntEquivValuationSubring p).symm a
  have ha : padicIntEquivValuationSubring p z = a :=
    (padicIntEquivValuationSubring p).apply_symm_apply a
  rw [← ha]
  rw [show
    padicValuationSubringToCompletedUnramifiedWittRing p
        (padicIntEquivValuationSubring p z) =
      padicIntToCompletedUnramifiedWittRing p z by
    change
      padicIntToCompletedUnramifiedWittRing p
          ((padicIntEquivValuationSubring p).symm
            (padicIntEquivValuationSubring p z)) =
        padicIntToCompletedUnramifiedWittRing p z
    rw [RingEquiv.symm_apply_apply]]
  change
    algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (algebraMap (padicCompletedUnramifiedWittRing p)
          (padicCompletedUnramifiedField p)
          (padicIntToCompletedUnramifiedWittRing p z)) =
      algebraMap (padicCompletedUnramifiedField p)
        (padicCompletedLevelField p n)
        (algebraMap ℚ_[p] (padicCompletedUnramifiedField p)
          (algebraMap ℤ_[p] ℚ_[p] z))
  rw [padicCompletedUnramifiedField_algebraMap_padicInt]

/-- Polynomial evaluation through the integral coefficient map agrees,
after coercion, with evaluation through the field coefficient map. -/
theorem padicCompletedLevelPadicIntegerPolynomialEval_coe
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (P : Polynomial (padicLocalField p).valuationSubring) :
    ((Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x P :
          (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n) =
      Polynomial.eval₂
        (padicCompletedLevelPadicFieldCoefficientHom p n)
        (x : padicCompletedLevelField p n) P := by
  let target := padicCompletedLevelCompleteDVF p n
  let i : target.valuationSubring →+*
      padicCompletedLevelField p n :=
    target.valuation.valuationSubring.subtype
  have hcomp :
      i.comp (padicCompletedLevelPadicIntegerCoefficientHom p n) =
        padicCompletedLevelPadicFieldCoefficientHom p n := by
    ext a
    exact padicCompletedLevelPadicIntegerCoefficientHom_coe p n a
  change
    i (Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x P) =
      Polynomial.eval₂
        (padicCompletedLevelPadicFieldCoefficientHom p n) (i x) P
  rw [Polynomial.hom_eval₂, hcomp]

private theorem padicCompletedPrimitiveRoot_standardPrimitivePolynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicFieldCoefficientHom p n)
        (padicCompletedPrimitiveRoot p n)
        (standardLubinTatePrimitivePolynomial
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) =
      0 := by
  have hroot := padicCompletedPrimitiveRoot_isRoot p n
  simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
    standardLubinTatePrimitivePolynomialOverField,
    padicCompletedLevelPadicFieldCoefficientHom,
    Polynomial.eval_map, Polynomial.eval₂_map] using hroot

/-- The chosen primitive point in the completed level is killed by the
`n + 1`-fold standard p-adic Lubin--Tate iterate. -/
theorem padicCompletedPrimitiveRoot_iterate_succ_eq_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicFieldCoefficientHom p n)
        (padicCompletedPrimitiveRoot p n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) (n + 1)) =
      0 := by
  let F := padicLocalField p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let φ := padicCompletedLevelPadicFieldCoefficientHom p n
  let x := padicCompletedPrimitiveRoot p n
  have hfactor :=
    congrArg (Polynomial.eval₂ φ x)
      (standardLubinTatePolynomialIterate_succ_factor F π n)
  rw [Polynomial.eval₂_mul,
    padicCompletedPrimitiveRoot_standardPrimitivePolynomial p n,
    mul_zero] at hfactor
  simpa only [F, π, φ, x] using hfactor

/-- The chosen completed primitive point is not killed one level early. -/
theorem padicCompletedPrimitiveRoot_iterate_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicFieldCoefficientHom p n)
        (padicCompletedPrimitiveRoot p n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) ≠
      0 := by
  let F := padicLocalField p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let E := padicCompletedUnramifiedField p
  let L := padicCompletedLevelField p n
  let φK : ℚ_[p] →+* L :=
    (algebraMap E L).comp (algebraMap ℚ_[p] E)
  let φO : F.valuationSubring →+* L :=
    φK.comp (algebraMap F.valuationSubring ℚ_[p])
  let x := padicCompletedPrimitiveRoot p n
  intro hzero
  have hroot := padicCompletedPrimitiveRoot_isRoot p n
  have hrootField :
      Polynomial.eval₂ φK x
          (standardLubinTatePrimitivePolynomialOverField F π n) =
        0 := by
    simpa [Polynomial.IsRoot, padicCompletedPrimitivePolynomial,
      Polynomial.eval_map, Polynomial.eval₂_map, F, π, E, L, φK, x] using
        hroot
  have hequation :
      Polynomial.eval₂ φO x
            (standardLubinTatePolynomialIterate F π n) ^
          (Nat.card F.residueField - 1) +
        φK (π : ℚ_[p]) =
      0 := by
    calc
      _ =
          Polynomial.eval₂ φK x
            (standardLubinTatePrimitivePolynomialOverField F π n) := by
        symm
        exact
          standardLubinTatePrimitivePolynomialOverField_eval₂
            F π φK n x
      _ = 0 := hrootField
  have hzero' :
      Polynomial.eval₂ φO x
          (standardLubinTatePolynomialIterate F π n) =
        0 := by
    simpa only [φO, φK, F, π, E, L, x,
      padicCompletedLevelPadicFieldCoefficientHom] using hzero
  rw [hzero', zero_pow, zero_add] at hequation
  · apply (padicMultiplicativeLubinTateSeries_isUniformizer p).ne_zero
    apply φK.injective
    simpa only [F, π, map_zero] using hequation
  · exact Nat.sub_ne_zero_of_lt
      (Finite.one_lt_card : 1 < Nat.card F.residueField)

/-- Integral form of the exact completed primitive-point torsion
relation at level `n + 1`. -/
theorem padicCompletedPrimitiveRootInteger_iterate_succ_eq_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedPrimitiveRootInteger p n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) (n + 1)) =
      0 := by
  apply Subtype.ext
  change
    ((Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedPrimitiveRootInteger p n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) (n + 1)) :
      (padicCompletedLevelCompleteDVF p n).valuationSubring) :
        padicCompletedLevelField p n) =
      0
  rw [padicCompletedLevelPadicIntegerPolynomialEval_coe]
  exact padicCompletedPrimitiveRoot_iterate_succ_eq_zero p n

/-- The integral completed primitive point is not killed by the
level-`n` standard iterate. -/
theorem padicCompletedPrimitiveRootInteger_iterate_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n)
        (padicCompletedPrimitiveRootInteger p n)
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) n) ≠
      0 := by
  intro hzero
  apply padicCompletedPrimitiveRoot_iterate_ne_zero p n
  have hcoe := congrArg
    (fun z : (padicCompletedLevelCompleteDVF p n).valuationSubring =>
      (z : padicCompletedLevelField p n)) hzero
  simpa [map_zero,
    padicCompletedLevelPadicIntegerPolynomialEval_coe,
    padicCompletedPrimitiveRootInteger_coe] using hcoe

/-- Completed-level power-series evaluation is independent of the proof
that its evaluation point is topologically nilpotent. -/
theorem padicCompletedLevelPowerSeriesEval_congr_point
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy : x = y)
    (f : PowerSeries (padicCompletedUnramifiedWittRing p)) :
    padicCompletedLevelPowerSeriesEval p n x hx f =
      padicCompletedLevelPowerSeriesEval p n y hy f := by
  subst y
  rfl

/-- A completed-level power-series evaluation with zero constant
coefficient and a unit linear coefficient is injective on convergent points. -/
theorem
    padicCompletedLevelPowerSeriesEval_injective_of_unitLinearCoefficient
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (f : PowerSeries (padicCompletedUnramifiedWittRing p))
    (hconstant : PowerSeries.constantCoeff f = 0)
    (hlinear : IsUnit (PowerSeries.coeff 1 f))
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      padicCompletedLevelPowerSeriesEval p n x hx f =
        padicCompletedLevelPowerSeriesEval p n y hy f) :
    x = y := by
  let g := f.substInvOfIsUnit hlinear
  have hf : PowerSeries.HasSubst f :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hconstant
  have hg : PowerSeries.HasSubst g := by
    simpa only [g] using
      (PowerSeries.HasSubst.substInvOfIsUnit f hlinear)
  let xf := padicCompletedLevelPowerSeriesEval p n x hx f
  let yf := padicCompletedLevelPowerSeriesEval p n y hy f
  let hxf : PowerSeries.HasEval xf :=
    padicCompletedLevelPowerSeriesEval_hasEval p n x hx f hf
  let hyf : PowerSeries.HasEval yf :=
    padicCompletedLevelPowerSeriesEval_hasEval p n y hy f hf
  let evalInverse :
      {z : (padicCompletedLevelCompleteDVF p n).valuationSubring //
        PowerSeries.HasEval z} →
        (padicCompletedLevelCompleteDVF p n).valuationSubring :=
    fun z =>
      padicCompletedLevelPowerSeriesEval p n z.1 z.2 g
  let packedX :
      {z : (padicCompletedLevelCompleteDVF p n).valuationSubring //
        PowerSeries.HasEval z} :=
    ⟨xf, hxf⟩
  let packedY :
      {z : (padicCompletedLevelCompleteDVF p n).valuationSubring //
        PowerSeries.HasEval z} :=
    ⟨yf, hyf⟩
  have hpacked : packedX = packedY := by
    apply Subtype.ext
    exact hxy
  have hxback : evalInverse packedX = x := by
    calc
      evalInverse packedX =
          padicCompletedLevelPowerSeriesEval p n x hx
            (PowerSeries.subst f g) := by
        exact
          (padicCompletedLevelPowerSeriesEval_subst p n x hx
            f g hf hxf).symm
      _ =
          padicCompletedLevelPowerSeriesEval p n x hx
            PowerSeries.X := by
        rw [show PowerSeries.subst f g = PowerSeries.X by
          simpa only [g] using
            (PowerSeries.subst_substInvOfIsUnit_left
              f hconstant hlinear)]
      _ = x :=
        padicCompletedLevelPowerSeriesEval_X p n x hx
  have hyback : evalInverse packedY = y := by
    calc
      evalInverse packedY =
          padicCompletedLevelPowerSeriesEval p n y hy
            (PowerSeries.subst f g) := by
        exact
          (padicCompletedLevelPowerSeriesEval_subst p n y hy
            f g hf hyf).symm
      _ =
          padicCompletedLevelPowerSeriesEval p n y hy
            PowerSeries.X := by
        rw [show PowerSeries.subst f g = PowerSeries.X by
          simpa only [g] using
            (PowerSeries.subst_substInvOfIsUnit_left
              f hconstant hlinear)]
      _ = y :=
        padicCompletedLevelPowerSeriesEval_X p n y hy
  exact hxback.symm.trans
    ((congrArg evalInverse hpacked).trans hyback)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.CompletedScalarEndomorphism
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Completed standard and multiplicative scalar endomorphisms

This module extends the standard-to-multiplicative comparison and scalar
endomorphisms to the completed unramified Witt ring.  It proves the genuine
composition, torsion, and injectivity identities for their analytic actions.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

attribute [local instance 50]
  padicCompletedMultiplicativeWittUniformSpace

attribute [local instance]
  padicCompletedMultiplicativeTargetWithIdeal
  padicCompletedMultiplicativeTargetCompleteSpace
  padicCompletedMultiplicativeTargetT2Space

/-- The standard-to-multiplicative intertwiner after extending its
`ℚ_p`-integral coefficients to the completed unramified Witt ring. -/
noncomputable def padicCompletedStandardToMultiplicativeIntertwiner
    (p : ℕ) [Fact p.Prime] :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (padicStandardToMultiplicativeIntertwiner p)

/-- Witt Frobenius fixes the completed standard-to-multiplicative
intertwiner because all of its coefficients descend from the p-adic
valuation ring. -/
theorem padicCompletedStandardToMultiplicativeIntertwiner_frobenius
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.map WittVector.frobenius
        (padicCompletedStandardToMultiplicativeIntertwiner p) =
      padicCompletedStandardToMultiplicativeIntertwiner p := by
  apply PowerSeries.ext
  intro m
  simp [padicCompletedStandardToMultiplicativeIntertwiner,
    PowerSeries.coeff_map,
    padicValuationSubringToCompletedUnramifiedWittRing_frobenius]

/-- The completed standard-to-multiplicative intertwiner has zero constant
coefficient. -/
theorem padicCompletedStandardToMultiplicativeIntertwiner_constantCoeff
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff
        (padicCompletedStandardToMultiplicativeIntertwiner p) = 0 := by
  have hconstant :=
    (padicStandardToMultiplicativeIntertwiner_hasLinearTerm p).constantCoeff_eq_zero
  change
    padicValuationSubringToCompletedUnramifiedWittRing p
        (PowerSeries.constantCoeff
          (padicStandardToMultiplicativeIntertwiner p)) = 0
  rw [PowerSeries.constantCoeff_eq, hconstant, map_zero]

/-- The completed standard-to-multiplicative intertwiner admits formal
substitution and convergent evaluation at topologically nilpotent points. -/
theorem padicCompletedStandardToMultiplicativeIntertwiner_hasSubst
    (p : ℕ) [Fact p.Prime] :
    PowerSeries.HasSubst
      (padicCompletedStandardToMultiplicativeIntertwiner p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (padicCompletedStandardToMultiplicativeIntertwiner_constantCoeff p)

/-- Evaluation of the completed standard-to-multiplicative comparison is
injective on topologically nilpotent completed-level integers. -/
theorem padicCompletedStandardToMultiplicativeIntertwiner_eval_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      padicCompletedLevelPowerSeriesEval p n x hx
          (padicCompletedStandardToMultiplicativeIntertwiner p) =
        padicCompletedLevelPowerSeriesEval p n y hy
          (padicCompletedStandardToMultiplicativeIntertwiner p)) :
    x = y := by
  apply
    padicCompletedLevelPowerSeriesEval_injective_of_unitLinearCoefficient
      p n (padicCompletedStandardToMultiplicativeIntertwiner p)
      (padicCompletedStandardToMultiplicativeIntertwiner_constantCoeff p)
      ?_ hx hy hxy
  rw [padicCompletedStandardToMultiplicativeIntertwiner,
    PowerSeries.coeff_map,
    padicStandardToMultiplicativeIntertwiner_coeff_one,
    map_one]
  exact isUnit_one

/-- A standard p-adic Lubin--Tate scalar endomorphism after extending its
coefficients to the completed unramified Witt ring. -/
noncomputable def padicCompletedStandardScalarEndomorphism
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  PowerSeries.map
    (padicValuationSubringToCompletedUnramifiedWittRing p)
    (standardLubinTateEndomorphism
      (padicMultiplicativeLubinTateSeries_isUniformizer p) a)

/-- Completed standard scalar endomorphisms have zero constant
coefficient. -/
theorem padicCompletedStandardScalarEndomorphism_constantCoeff
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.constantCoeff
        (padicCompletedStandardScalarEndomorphism p a) =
      0 := by
  have hconstant :=
    (standardLubinTateEndomorphism_hasLinearTerm
      (padicMultiplicativeLubinTateSeries_isUniformizer p) a
      ).constantCoeff_eq_zero
  change
    padicValuationSubringToCompletedUnramifiedWittRing p
        (PowerSeries.constantCoeff
          (standardLubinTateEndomorphism
            (padicMultiplicativeLubinTateSeries_isUniformizer p) a)) =
      0
  rw [PowerSeries.constantCoeff_eq, hconstant, map_zero]

/-- Completed standard scalar endomorphisms support formal substitution. -/
theorem padicCompletedStandardScalarEndomorphism_hasSubst
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasSubst
      (padicCompletedStandardScalarEndomorphism p a) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (padicCompletedStandardScalarEndomorphism_constantCoeff p a)

/-- Multiplication of standard p-adic scalars is composition after
completed coefficient extension. -/
theorem padicCompletedStandardScalarEndomorphism_mul
    (p : ℕ) [Fact p.Prime]
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedStandardScalarEndomorphism p (a * b) =
      PowerSeries.subst
        (padicCompletedStandardScalarEndomorphism p b)
        (padicCompletedStandardScalarEndomorphism p a) := by
  let f :=
    padicValuationSubringToCompletedUnramifiedWittRing p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let A := standardLubinTateEndomorphism hπ a
  let B := standardLubinTateEndomorphism hπ b
  calc
    padicCompletedStandardScalarEndomorphism p (a * b) =
        PowerSeries.map f (PowerSeries.subst B A) := by
      exact congrArg (PowerSeries.map f)
        (standardLubinTateEndomorphism_mul hπ a b)
    _ =
        PowerSeries.subst (PowerSeries.map f B)
          (PowerSeries.map f A) := by
      change
        MvPowerSeries.map f (PowerSeries.subst B A) =
          PowerSeries.subst (PowerSeries.map f B)
            (PowerSeries.map f A)
      exact
        PowerSeries.map_subst
          (standardLubinTateEndomorphism_hasLinearTerm hπ b
            ).hasSubst A
    _ =
        PowerSeries.subst
          (padicCompletedStandardScalarEndomorphism p b)
          (padicCompletedStandardScalarEndomorphism p a) := by
      rfl

/-- The completed standard-to-multiplicative comparison intertwines the
actual completed scalar endomorphisms. -/
theorem
    padicCompletedStandardToMultiplicativeIntertwiner_endomorphism
    (p : ℕ) [Fact p.Prime]
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.subst
        (padicCompletedStandardScalarEndomorphism p a)
        (padicCompletedStandardToMultiplicativeIntertwiner p) =
      PowerSeries.subst
        (padicCompletedStandardToMultiplicativeIntertwiner p)
        (padicCompletedMultiplicativeScalarEndomorphism p a) := by
  let f :=
    padicValuationSubringToCompletedUnramifiedWittRing p
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let S := standardLubinTateEndomorphism hπ a
  let H := padicStandardToMultiplicativeIntertwiner p
  let M :=
    recursiveIntertwiner hπ
      (padicMultiplicativeLubinTateSeries p)
      (padicMultiplicativeLubinTateSeries p)
      (fun _ : Unit => a)
  calc
    PowerSeries.subst
        (padicCompletedStandardScalarEndomorphism p a)
        (padicCompletedStandardToMultiplicativeIntertwiner p) =
        PowerSeries.map f (PowerSeries.subst S H) := by
      change
        PowerSeries.subst (PowerSeries.map f S)
            (PowerSeries.map f H) =
          PowerSeries.map f (PowerSeries.subst S H)
      symm
      change
        MvPowerSeries.map f (PowerSeries.subst S H) =
          PowerSeries.subst (PowerSeries.map f S)
            (PowerSeries.map f H)
      exact
        PowerSeries.map_subst
          (standardLubinTateEndomorphism_hasLinearTerm hπ a
            ).hasSubst H
    _ = PowerSeries.map f (PowerSeries.subst H M) := by
      rw [padicStandardToMultiplicativeIntertwiner_endomorphism]
    _ =
        PowerSeries.subst
          (padicCompletedStandardToMultiplicativeIntertwiner p)
          (padicCompletedMultiplicativeScalarEndomorphism p a) := by
      change
        MvPowerSeries.map f (PowerSeries.subst H M) =
          PowerSeries.subst (PowerSeries.map f H)
            (PowerSeries.map f M)
      exact
        PowerSeries.map_subst
          (padicStandardToMultiplicativeIntertwiner_hasSubst p) M

/-- Analytic action of a completed standard scalar endomorphism on a
topologically nilpotent point. -/
noncomputable def padicCompletedStandardScalarEndomorphismValue
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedLevelPowerSeriesEval p n x hx
    (padicCompletedStandardScalarEndomorphism p a)

/-- A completed standard scalar value remains a convergent evaluation
point. -/
theorem padicCompletedStandardScalarEndomorphismValue_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasEval
      (padicCompletedStandardScalarEndomorphismValue p n x hx a) :=
  padicCompletedLevelPowerSeriesEval_hasEval p n x hx
    (padicCompletedStandardScalarEndomorphism p a)
    (padicCompletedStandardScalarEndomorphism_hasSubst p a)

/-- Multiplication of standard scalars is composition of their completed
analytic actions. -/
theorem padicCompletedStandardScalarEndomorphismValue_mul
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedStandardScalarEndomorphismValue p n x hx (a * b) =
      padicCompletedStandardScalarEndomorphismValue p n
        (padicCompletedStandardScalarEndomorphismValue p n x hx b)
        (padicCompletedStandardScalarEndomorphismValue_hasEval
          p n x hx b) a := by
  rw [padicCompletedStandardScalarEndomorphismValue,
    padicCompletedStandardScalarEndomorphism_mul]
  exact
    padicCompletedLevelPowerSeriesEval_subst p n x hx
      (padicCompletedStandardScalarEndomorphism p b)
      (padicCompletedStandardScalarEndomorphism p a)
      (padicCompletedStandardScalarEndomorphism_hasSubst p b)
      (padicCompletedStandardScalarEndomorphismValue_hasEval
        p n x hx b)

/-- The scalar `1` acts by the identity series after completed coefficient
extension. -/
@[simp]
theorem padicCompletedStandardScalarEndomorphism_one
    (p : ℕ) [Fact p.Prime] :
    padicCompletedStandardScalarEndomorphism p 1 =
      PowerSeries.X := by
  exact (congrArg
    (PowerSeries.map (padicValuationSubringToCompletedUnramifiedWittRing p))
    (standardLubinTateEndomorphism_one
      (padicMultiplicativeLubinTateSeries_isUniformizer p))).trans
    (PowerSeries.map_X _)

/-- The standard uniformizer acts by the defining standard Lubin--Tate
series after completed coefficient extension. -/
theorem padicCompletedStandardScalarEndomorphism_uniformizer
    (p : ℕ) [Fact p.Prime] :
    padicCompletedStandardScalarEndomorphism p
        (padicIntEquivValuationSubring p (p : ℤ_[p])) =
      PowerSeries.map
        (padicValuationSubringToCompletedUnramifiedWittRing p)
        (standardLubinTateSeries
          (padicMultiplicativeLubinTateSeries_isUniformizer p)
          ).toPowerSeries := by
  exact congrArg
    (PowerSeries.map (padicValuationSubringToCompletedUnramifiedWittRing p))
    (SameUniformizer.standardLubinTateEndomorphism_uniformizer
      (padicMultiplicativeLubinTateSeries_isUniformizer p))

/-- The completed analytic action of scalar `1` fixes its input. -/
@[simp]
theorem padicCompletedStandardScalarEndomorphismValue_one
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedStandardScalarEndomorphismValue p n x hx 1 =
      x := by
  rw [padicCompletedStandardScalarEndomorphismValue,
    padicCompletedStandardScalarEndomorphism_one,
    padicCompletedLevelPowerSeriesEval_X]

/-- Every completed standard scalar endomorphism fixes the zero point. -/
theorem padicCompletedStandardScalarEndomorphismValue_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : (padicLocalField p).valuationSubring) :
    padicCompletedStandardScalarEndomorphismValue p n
        0 PowerSeries.HasEval.zero a =
      0 := by
  obtain ⟨B, hB⟩ :
      (PowerSeries.X :
          PowerSeries (padicCompletedUnramifiedWittRing p)) ∣
        padicCompletedStandardScalarEndomorphism p a := by
    rw [PowerSeries.X_dvd_iff]
    exact padicCompletedStandardScalarEndomorphism_constantCoeff p a
  rw [padicCompletedStandardScalarEndomorphismValue,
    hB, map_mul, padicCompletedLevelPowerSeriesEval_X, zero_mul]

/-- Evaluating a coefficient-extended polynomial as a completed power
series agrees with integral polynomial evaluation. -/
theorem padicCompletedLevelPowerSeriesEval_map_polynomial
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (P : Polynomial (padicLocalField p).valuationSubring) :
    padicCompletedLevelPowerSeriesEval p n x hx
        (PowerSeries.map
          (padicValuationSubringToCompletedUnramifiedWittRing p)
          (P : PowerSeries (padicLocalField p).valuationSubring)) =
      Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x P := by
  rw [← Polynomial.polynomial_map_coe,
    padicCompletedLevelPowerSeriesEval_coe,
    Polynomial.eval₂_map]
  rfl

/-- Evaluating the scalar `π ^ r` on any completed-level nilpotent point
is evaluation of the `r`-fold standard division-polynomial iterate. -/
theorem padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) (r : ℕ) :
    padicCompletedStandardScalarEndomorphismValue p n x hx
        ((padicIntEquivValuationSubring p (p : ℤ_[p])) ^ r) =
      Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x
        (standardLubinTatePolynomialIterate
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) r) := by
  let hπ := padicMultiplicativeLubinTateSeries_isUniformizer p
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  change
    padicCompletedStandardScalarEndomorphismValue p n x hx (π ^ r) =
      Polynomial.eval₂
        (padicCompletedLevelPadicIntegerCoefficientHom p n) x
        (standardLubinTatePolynomialIterate
          (padicLocalField p) π r)
  induction r with
  | zero =>
      rw [pow_zero,
        padicCompletedStandardScalarEndomorphismValue_one,
        standardLubinTatePolynomialIterate_zero,
        Polynomial.eval₂_X]
  | succ r ih =>
      rw [pow_succ',
        padicCompletedStandardScalarEndomorphismValue_mul]
      rw [padicCompletedStandardScalarEndomorphismValue,
        padicCompletedStandardScalarEndomorphism_uniformizer,
        ← standardLubinTatePolynomial_toPowerSeries_eq_series hπ,
        padicCompletedLevelPowerSeriesEval_map_polynomial,
        ih,
        standardLubinTatePolynomialIterate_succ,
        Polynomial.eval₂_comp]

/-- Analytic action of a completed multiplicative scalar endomorphism. -/
noncomputable def padicCompletedMultiplicativeScalarEndomorphismValue
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedLevelPowerSeriesEval p n x hx
    (padicCompletedMultiplicativeScalarEndomorphism p a)

/-- A completed multiplicative scalar value remains a convergent
evaluation point. -/
theorem padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    PowerSeries.HasEval
      (padicCompletedMultiplicativeScalarEndomorphismValue
        p n x hx a) :=
  padicCompletedLevelPowerSeriesEval_hasEval p n x hx
    (padicCompletedMultiplicativeScalarEndomorphism p a)
    (padicCompletedMultiplicativeScalarEndomorphism_hasSubst p a)

/-- Multiplication of multiplicative scalars is composition of their
completed analytic actions. -/
theorem padicCompletedMultiplicativeScalarEndomorphismValue_mul
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a b : (padicLocalField p).valuationSubring) :
    padicCompletedMultiplicativeScalarEndomorphismValue
        p n x hx (a * b) =
      padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativeScalarEndomorphismValue
          p n x hx b)
        (padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
          p n x hx b) a := by
  rw [padicCompletedMultiplicativeScalarEndomorphismValue,
    padicCompletedMultiplicativeScalarEndomorphism_mul]
  exact
    padicCompletedLevelPowerSeriesEval_subst p n x hx
      (padicCompletedMultiplicativeScalarEndomorphism p b)
      (padicCompletedMultiplicativeScalarEndomorphism p a)
      (padicCompletedMultiplicativeScalarEndomorphism_hasSubst p b)
      (padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
        p n x hx b)

/-- Every completed multiplicative scalar endomorphism fixes the zero
point. -/
theorem padicCompletedMultiplicativeScalarEndomorphismValue_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (a : (padicLocalField p).valuationSubring) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        0 PowerSeries.HasEval.zero a =
      0 := by
  obtain ⟨B, hB⟩ :
      (PowerSeries.X :
          PowerSeries (padicCompletedUnramifiedWittRing p)) ∣
        padicCompletedMultiplicativeScalarEndomorphism p a := by
    rw [PowerSeries.X_dvd_iff]
    exact
      padicCompletedMultiplicativeScalarEndomorphism_constantCoeff p a
  rw [padicCompletedMultiplicativeScalarEndomorphismValue,
    hB, map_mul, padicCompletedLevelPowerSeriesEval_X, zero_mul]

/-- A p-adic unit scalar acts injectively on all topologically nilpotent
completed-level integers. -/
theorem
    padicCompletedMultiplicativeScalarEndomorphismValue_unit_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      padicCompletedMultiplicativeScalarEndomorphismValue p n x hx
          (u : (padicLocalField p).valuationSubring) =
        padicCompletedMultiplicativeScalarEndomorphismValue p n y hy
          (u : (padicLocalField p).valuationSubring)) :
    x = y := by
  apply
    padicCompletedLevelPowerSeriesEval_injective_of_unitLinearCoefficient
      p n
      (padicCompletedMultiplicativeScalarEndomorphism p
        (u : (padicLocalField p).valuationSubring))
      (padicCompletedMultiplicativeScalarEndomorphism_constantCoeff p
        (u : (padicLocalField p).valuationSubring))
      ?_ hx hy hxy
  rw [padicCompletedMultiplicativeScalarEndomorphism_coeff_one]
  change IsUnit
    (((padicValuationUnitToCompletedUnramifiedWittUnit p u :
      (padicCompletedUnramifiedWittRing p)ˣ) :
        padicCompletedUnramifiedWittRing p))
  exact (padicValuationUnitToCompletedUnramifiedWittUnit p u).isUnit

/-- The scalar-one completed multiplicative endomorphism fixes every
topologically nilpotent completed-level integer. -/
@[simp]
theorem padicCompletedMultiplicativeScalarEndomorphismValue_one
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n x hx 1 =
      x := by
  apply
    padicCompletedMultiplicativeScalarEndomorphismValue_unit_injective
      p n (1 : (padicLocalField p).valuationSubringˣ)
      (padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
        p n x hx 1) hx
  simpa only [Units.val_one, one_mul] using
    (padicCompletedMultiplicativeScalarEndomorphismValue_mul
      p n x hx
        (1 : (padicLocalField p).valuationSubring)
        (1 : (padicLocalField p).valuationSubring)).symm

/-- Acting first by the inverse of a p-adic unit and then by the unit
itself recovers every topologically nilpotent completed-level integer. -/
theorem
    padicCompletedMultiplicativeScalarEndomorphismValue_unit_after_inverse
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (u : (padicLocalField p).valuationSubringˣ) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativeScalarEndomorphismValue p n x hx
          ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
            (padicLocalField p).valuationSubring))
        (padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
          p n x hx
          ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
            (padicLocalField p).valuationSubring))
        (u : (padicLocalField p).valuationSubring) =
      x := by
  calc
    _ =
        padicCompletedMultiplicativeScalarEndomorphismValue p n x hx
          ((u : (padicLocalField p).valuationSubring) *
            ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
              (padicLocalField p).valuationSubring)) :=
      (padicCompletedMultiplicativeScalarEndomorphismValue_mul
        p n x hx
          (u : (padicLocalField p).valuationSubring)
          ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
            (padicLocalField p).valuationSubring)).symm
    _ = x := by
      rw [show
        (u : (padicLocalField p).valuationSubring) *
            ((u⁻¹ : (padicLocalField p).valuationSubringˣ) :
              (padicLocalField p).valuationSubring) = 1 by
          simp,
        padicCompletedMultiplicativeScalarEndomorphismValue_one]

/-- Completed analytic evaluation of the standard-to-multiplicative
comparison carries every standard scalar action to the actual
multiplicative scalar action. -/
theorem
    padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (x : (padicCompletedLevelCompleteDVF p n).valuationSubring)
    (hx : PowerSeries.HasEval x)
    (a : (padicLocalField p).valuationSubring) :
    padicCompletedLevelPowerSeriesEval p n
        (padicCompletedStandardScalarEndomorphismValue p n x hx a)
        (padicCompletedStandardScalarEndomorphismValue_hasEval
          p n x hx a)
        (padicCompletedStandardToMultiplicativeIntertwiner p) =
      padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedLevelPowerSeriesEval p n x hx
          (padicCompletedStandardToMultiplicativeIntertwiner p))
        (padicCompletedLevelPowerSeriesEval_hasEval p n x hx
          (padicCompletedStandardToMultiplicativeIntertwiner p)
          (padicCompletedStandardToMultiplicativeIntertwiner_hasSubst p))
        a := by
  let S := padicCompletedStandardScalarEndomorphism p a
  let H := padicCompletedStandardToMultiplicativeIntertwiner p
  let M := padicCompletedMultiplicativeScalarEndomorphism p a
  let xS := padicCompletedStandardScalarEndomorphismValue p n x hx a
  let xH := padicCompletedLevelPowerSeriesEval p n x hx H
  let hxS : PowerSeries.HasEval xS :=
    padicCompletedStandardScalarEndomorphismValue_hasEval p n x hx a
  let hxH : PowerSeries.HasEval xH :=
    padicCompletedLevelPowerSeriesEval_hasEval p n x hx H
      (padicCompletedStandardToMultiplicativeIntertwiner_hasSubst p)
  calc
    padicCompletedLevelPowerSeriesEval p n xS hxS H =
        padicCompletedLevelPowerSeriesEval p n x hx
          (PowerSeries.subst S H) := by
      exact
        (padicCompletedLevelPowerSeriesEval_subst p n x hx
          S H (padicCompletedStandardScalarEndomorphism_hasSubst p a)
          hxS).symm
    _ =
        padicCompletedLevelPowerSeriesEval p n x hx
          (PowerSeries.subst H M) := by
      rw [
        padicCompletedStandardToMultiplicativeIntertwiner_endomorphism]
    _ =
        padicCompletedLevelPowerSeriesEval p n xH hxH M := by
      exact
        padicCompletedLevelPowerSeriesEval_subst p n x hx
          H M
          (padicCompletedStandardToMultiplicativeIntertwiner_hasSubst p)
          hxH

/-- A p-adic unit scalar acts injectively through the completed standard
Lubin--Tate endomorphism on all topologically nilpotent completed-level
integers. -/
theorem
    padicCompletedStandardScalarEndomorphismValue_unit_injective
    (p : ℕ) [Fact p.Prime] (n : ℕ)
    (u : (padicLocalField p).valuationSubringˣ)
    {x y : (padicCompletedLevelCompleteDVF p n).valuationSubring}
    (hx : PowerSeries.HasEval x) (hy : PowerSeries.HasEval y)
    (hxy :
      padicCompletedStandardScalarEndomorphismValue p n x hx
          (u : (padicLocalField p).valuationSubring) =
        padicCompletedStandardScalarEndomorphismValue p n y hy
          (u : (padicLocalField p).valuationSubring)) :
    x = y := by
  let H := padicCompletedStandardToMultiplicativeIntertwiner p
  let xH := padicCompletedLevelPowerSeriesEval p n x hx H
  let yH := padicCompletedLevelPowerSeriesEval p n y hy H
  let hxH : PowerSeries.HasEval xH :=
    padicCompletedLevelPowerSeriesEval_hasEval p n x hx H
      (padicCompletedStandardToMultiplicativeIntertwiner_hasSubst p)
  let hyH : PowerSeries.HasEval yH :=
    padicCompletedLevelPowerSeriesEval_hasEval p n y hy H
      (padicCompletedStandardToMultiplicativeIntertwiner_hasSubst p)
  have hmult :
      padicCompletedMultiplicativeScalarEndomorphismValue p n xH hxH
          (u : (padicLocalField p).valuationSubring) =
        padicCompletedMultiplicativeScalarEndomorphismValue p n yH hyH
          (u : (padicLocalField p).valuationSubring) := by
    calc
      _ =
          padicCompletedLevelPowerSeriesEval p n
            (padicCompletedStandardScalarEndomorphismValue
              p n x hx (u : (padicLocalField p).valuationSubring))
            (padicCompletedStandardScalarEndomorphismValue_hasEval
              p n x hx (u : (padicLocalField p).valuationSubring))
            H := by
        symm
        exact
          padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
            p n x hx (u : (padicLocalField p).valuationSubring)
      _ =
          padicCompletedLevelPowerSeriesEval p n
            (padicCompletedStandardScalarEndomorphismValue
              p n y hy (u : (padicLocalField p).valuationSubring))
            (padicCompletedStandardScalarEndomorphismValue_hasEval
              p n y hy (u : (padicLocalField p).valuationSubring))
            H := by
        exact
          padicCompletedLevelPowerSeriesEval_congr_point p n
            (padicCompletedStandardScalarEndomorphismValue_hasEval
              p n x hx (u : (padicLocalField p).valuationSubring))
            (padicCompletedStandardScalarEndomorphismValue_hasEval
              p n y hy (u : (padicLocalField p).valuationSubring))
            hxy H
      _ =
          padicCompletedMultiplicativeScalarEndomorphismValue p n yH hyH
            (u : (padicLocalField p).valuationSubring) :=
        padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
          p n y hy (u : (padicLocalField p).valuationSubring)
  have hH : xH = yH := by
    exact
      padicCompletedMultiplicativeScalarEndomorphismValue_unit_injective
        p n u hxH hyH hmult
  exact
    padicCompletedStandardToMultiplicativeIntertwiner_eval_injective
      p n hx hy hH

/-- The completed standard-to-multiplicative comparison evaluates to zero
at the zero point. -/
theorem padicCompletedStandardToMultiplicativeIntertwiner_eval_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedLevelPowerSeriesEval p n
        0 PowerSeries.HasEval.zero
        (padicCompletedStandardToMultiplicativeIntertwiner p) =
      0 := by
  obtain ⟨B, hB⟩ :
      (PowerSeries.X :
          PowerSeries (padicCompletedUnramifiedWittRing p)) ∣
        padicCompletedStandardToMultiplicativeIntertwiner p := by
    rw [PowerSeries.X_dvd_iff]
    exact
      padicCompletedStandardToMultiplicativeIntertwiner_constantCoeff p
  rw [hB, map_mul,
    padicCompletedLevelPowerSeriesEval_X, zero_mul]

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.Padic.MultiplicativeEvaluation.CompletedPrimitivePoint
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed multiplicative primitive point

This module evaluates the completed multiplicative comparison at the chosen
completed standard primitive point.  It proves the exact standard and
changed-uniformizer torsion bounds and constructs the actual unit action on
that point.
-/

noncomputable section

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.CompleteDVF
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ValuationTheory.DiscreteValuationField
open SameUniformizer

attribute [local instance 50]
  padicCompletedMultiplicativeWittUniformSpace

attribute [local instance]
  padicCompletedMultiplicativeTargetWithIdeal
  padicCompletedMultiplicativeTargetCompleteSpace
  padicCompletedMultiplicativeTargetT2Space

/-- The completed multiplicative division point obtained by evaluating the
coefficient-extended comparison at the chosen completed standard primitive
point. -/
noncomputable def padicCompletedMultiplicativePrimitivePoint
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedLevelPowerSeriesEval p n
    (padicCompletedPrimitiveRootInteger p n)
    (padicCompletedPrimitiveRootInteger_hasEval p n)
    (padicCompletedStandardToMultiplicativeIntertwiner p)

/-- The completed multiplicative primitive point is topologically
nilpotent, so it is itself a valid power-series evaluation point. -/
theorem padicCompletedMultiplicativePrimitivePoint_hasEval
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    PowerSeries.HasEval
      (padicCompletedMultiplicativePrimitivePoint p n) := by
  exact
    padicCompletedLevelPowerSeriesEval_hasEval p n
      (padicCompletedPrimitiveRootInteger p n)
      (padicCompletedPrimitiveRootInteger_hasEval p n)
      (padicCompletedStandardToMultiplicativeIntertwiner p)
      (padicCompletedStandardToMultiplicativeIntertwiner_hasSubst p)

/-- The actual completed multiplicative primitive point is killed by the
scalar endomorphism for `π ^ (n + 1)`. -/
theorem
    padicCompletedMultiplicativePrimitivePoint_uniformizer_pow_succ_eq_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        ((padicIntEquivValuationSubring p (p : ℤ_[p])) ^ (n + 1)) =
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  change
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        (π ^ (n + 1)) =
      0
  have hbridge :=
    padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
      p n
      (padicCompletedPrimitiveRootInteger p n)
      (padicCompletedPrimitiveRootInteger_hasEval p n)
      (π ^ (n + 1))
  have hstandardPoint :
      padicCompletedStandardScalarEndomorphismValue p n
          (padicCompletedPrimitiveRootInteger p n)
          (padicCompletedPrimitiveRootInteger_hasEval p n)
          (π ^ (n + 1)) =
        0 := by
    have hUniformizer :=
      padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
        p n
        (padicCompletedPrimitiveRootInteger p n)
        (padicCompletedPrimitiveRootInteger_hasEval p n)
        (n + 1)
    change
      padicCompletedStandardScalarEndomorphismValue p n
          (padicCompletedPrimitiveRootInteger p n)
          (padicCompletedPrimitiveRootInteger_hasEval p n)
          (π ^ (n + 1)) =
        Polynomial.eval₂
          (padicCompletedLevelPadicIntegerCoefficientHom p n)
          (padicCompletedPrimitiveRootInteger p n)
          (standardLubinTatePolynomialIterate
            (padicLocalField p) π (n + 1)) at hUniformizer
    rw [hUniformizer]
    exact padicCompletedPrimitiveRootInteger_iterate_succ_eq_zero p n
  have hleftZero :
      padicCompletedLevelPowerSeriesEval p n
          (padicCompletedStandardScalarEndomorphismValue p n
            (padicCompletedPrimitiveRootInteger p n)
            (padicCompletedPrimitiveRootInteger_hasEval p n)
            (π ^ (n + 1)))
          (padicCompletedStandardScalarEndomorphismValue_hasEval p n
            (padicCompletedPrimitiveRootInteger p n)
            (padicCompletedPrimitiveRootInteger_hasEval p n)
            (π ^ (n + 1)))
          (padicCompletedStandardToMultiplicativeIntertwiner p) =
        0 := by
    calc
      _ =
          padicCompletedLevelPowerSeriesEval p n
            0 PowerSeries.HasEval.zero
            (padicCompletedStandardToMultiplicativeIntertwiner p) :=
        padicCompletedLevelPowerSeriesEval_congr_point p n
          (padicCompletedStandardScalarEndomorphismValue_hasEval p n
            (padicCompletedPrimitiveRootInteger p n)
            (padicCompletedPrimitiveRootInteger_hasEval p n)
            (π ^ (n + 1)))
          PowerSeries.HasEval.zero hstandardPoint
          (padicCompletedStandardToMultiplicativeIntertwiner p)
      _ = 0 :=
        padicCompletedStandardToMultiplicativeIntertwiner_eval_zero p n
  exact hbridge.symm.trans hleftZero

/-- The actual completed multiplicative primitive point is not killed by
the scalar endomorphism for `π ^ n`. -/
theorem
    padicCompletedMultiplicativePrimitivePoint_uniformizer_pow_ne_zero
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        ((padicIntEquivValuationSubring p (p : ℤ_[p])) ^ n) ≠
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  change
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        (π ^ n) ≠
      0
  intro hzero
  let lambda := padicCompletedPrimitiveRootInteger p n
  let hlambda := padicCompletedPrimitiveRootInteger_hasEval p n
  let lambdaN :=
    padicCompletedStandardScalarEndomorphismValue
      p n lambda hlambda (π ^ n)
  let hlambdaN : PowerSeries.HasEval lambdaN :=
    padicCompletedStandardScalarEndomorphismValue_hasEval
      p n lambda hlambda (π ^ n)
  have hbridge :=
    padicCompletedStandardToMultiplicativeIntertwiner_eval_endomorphism
      p n lambda hlambda (π ^ n)
  have hleftZero :
      padicCompletedLevelPowerSeriesEval p n lambdaN hlambdaN
          (padicCompletedStandardToMultiplicativeIntertwiner p) =
        0 := by
    exact hbridge.trans hzero
  have hlambdaNZero : lambdaN = 0 := by
    apply
      padicCompletedStandardToMultiplicativeIntertwiner_eval_injective
        p n hlambdaN PowerSeries.HasEval.zero
    exact hleftZero.trans
      (padicCompletedStandardToMultiplicativeIntertwiner_eval_zero
        p n).symm
  apply padicCompletedPrimitiveRootInteger_iterate_ne_zero p n
  rw [←
    padicCompletedStandardScalarEndomorphismValue_uniformizer_pow
      p n lambda hlambda n]
  exact hlambdaNZero

/-- The completed multiplicative primitive point is killed by the
`n + 1`-st power of the scalar `u p` defining the changed uniformizer. -/
theorem
    padicCompletedMultiplicativePrimitivePoint_changedUniformizer_pow_succ_eq_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        ((standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) ^ (n + 1)) =
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  let xπ :=
    padicCompletedMultiplicativeScalarEndomorphismValue
      p n x hx (π ^ (n + 1))
  let hxπ : PowerSeries.HasEval xπ :=
    padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
      p n x hx (π ^ (n + 1))
  have hxπZero : xπ = 0 := by
    change
      padicCompletedMultiplicativeScalarEndomorphismValue p n
          (padicCompletedMultiplicativePrimitivePoint p n)
          (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
          ((padicIntEquivValuationSubring p (p : ℤ_[p])) ^
            (n + 1)) =
        0
    exact
      padicCompletedMultiplicativePrimitivePoint_uniformizer_pow_succ_eq_zero
        p n
  change
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        x hx
        ((standardLubinTateChangedUniformizer
          (padicLocalField p) π u) ^ (n + 1)) =
      0
  calc
    _ =
        padicCompletedMultiplicativeScalarEndomorphismValue p n
          xπ hxπ
          ((u : (padicLocalField p).valuationSubring) ^ (n + 1)) := by
      rw [standardLubinTateChangedUniformizer_eq_unit_mul, mul_pow]
      simpa only [xπ, hxπ] using
        (padicCompletedMultiplicativeScalarEndomorphismValue_mul
          p n x hx
          ((u : (padicLocalField p).valuationSubring) ^ (n + 1))
          (π ^ (n + 1)))
    _ =
        padicCompletedMultiplicativeScalarEndomorphismValue p n
          0 PowerSeries.HasEval.zero
          ((u : (padicLocalField p).valuationSubring) ^ (n + 1)) := by
      exact
        padicCompletedLevelPowerSeriesEval_congr_point p n
          hxπ PowerSeries.HasEval.zero hxπZero
          (padicCompletedMultiplicativeScalarEndomorphism p
            ((u : (padicLocalField p).valuationSubring) ^ (n + 1)))
    _ = 0 :=
      padicCompletedMultiplicativeScalarEndomorphismValue_zero p n _

/-- The completed multiplicative primitive point is not killed one level
early by the scalar `u p`. -/
theorem
    padicCompletedMultiplicativePrimitivePoint_changedUniformizer_pow_ne_zero
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    padicCompletedMultiplicativeScalarEndomorphismValue p n
        (padicCompletedMultiplicativePrimitivePoint p n)
        (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
        ((standardLubinTateChangedUniformizer
          (padicLocalField p)
          (padicIntEquivValuationSubring p (p : ℤ_[p])) u) ^ n) ≠
      0 := by
  let π : (padicLocalField p).valuationSubring :=
    padicIntEquivValuationSubring p (p : ℤ_[p])
  intro hzero
  let x := padicCompletedMultiplicativePrimitivePoint p n
  let hx := padicCompletedMultiplicativePrimitivePoint_hasEval p n
  let xπ :=
    padicCompletedMultiplicativeScalarEndomorphismValue
      p n x hx (π ^ n)
  let hxπ : PowerSeries.HasEval xπ :=
    padicCompletedMultiplicativeScalarEndomorphismValue_hasEval
      p n x hx (π ^ n)
  change
    padicCompletedMultiplicativeScalarEndomorphismValue p n x hx
        ((standardLubinTateChangedUniformizer
          (padicLocalField p) π u) ^ n) =
      0 at hzero
  have hdecomp :
      padicCompletedMultiplicativeScalarEndomorphismValue p n
          x hx
          ((standardLubinTateChangedUniformizer
            (padicLocalField p) π u) ^ n) =
        padicCompletedMultiplicativeScalarEndomorphismValue p n
          xπ hxπ
          ((u : (padicLocalField p).valuationSubring) ^ n) := by
    rw [standardLubinTateChangedUniformizer_eq_unit_mul, mul_pow]
    simpa only [xπ, hxπ] using
      (padicCompletedMultiplicativeScalarEndomorphismValue_mul
        p n x hx
        ((u : (padicLocalField p).valuationSubring) ^ n)
        (π ^ n))
  have hunitZero :
      padicCompletedMultiplicativeScalarEndomorphismValue p n
          xπ hxπ
          ((u : (padicLocalField p).valuationSubring) ^ n) =
        0 :=
    hdecomp.symm.trans hzero
  have hunitZero' :
      padicCompletedMultiplicativeScalarEndomorphismValue p n
          xπ hxπ
          (((u ^ n : (padicLocalField p).valuationSubringˣ) :
            (padicLocalField p).valuationSubring)) =
        0 := by
    simpa only [Units.val_pow_eq_pow_val] using hunitZero
  have hxπZero : xπ = 0 := by
    apply
      padicCompletedMultiplicativeScalarEndomorphismValue_unit_injective
        p n (u ^ n) hxπ PowerSeries.HasEval.zero
    exact hunitZero'.trans
      (padicCompletedMultiplicativeScalarEndomorphismValue_zero p n
        ((u ^ n : (padicLocalField p).valuationSubringˣ) :
          (padicLocalField p).valuationSubring)).symm
  apply
    padicCompletedMultiplicativePrimitivePoint_uniformizer_pow_ne_zero
      p n
  change xπ = 0
  exact hxπZero

/-- The multiplicative scalar endomorphism attached to a `p`-adic unit,
with coefficients extended to the completed unramified Witt ring. -/
noncomputable def padicCompletedMultiplicativeUnitEndomorphism
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries (padicCompletedUnramifiedWittRing p) :=
  padicCompletedMultiplicativeScalarEndomorphism p
    (u : (padicLocalField p).valuationSubring)

/-- The completed multiplicative unit endomorphism admits formal
substitution. -/
theorem padicCompletedMultiplicativeUnitEndomorphism_hasSubst
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) :
    PowerSeries.HasSubst
      (padicCompletedMultiplicativeUnitEndomorphism p u) :=
  by
    simpa only [padicCompletedMultiplicativeUnitEndomorphism] using
      padicCompletedMultiplicativeScalarEndomorphism_hasSubst p
        (u : (padicLocalField p).valuationSubring)

/-- The action of a completed multiplicative unit endomorphism on the
completed multiplicative primitive point. -/
noncomputable def padicCompletedMultiplicativePrimitivePointUnitAction
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    (padicCompletedLevelCompleteDVF p n).valuationSubring :=
  padicCompletedLevelPowerSeriesEval p n
    (padicCompletedMultiplicativePrimitivePoint p n)
    (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
    (padicCompletedMultiplicativeUnitEndomorphism p u)

/-- The unit translate of the completed multiplicative primitive point is
again a convergent evaluation point. -/
theorem padicCompletedMultiplicativePrimitivePointUnitAction_hasEval
    (p : ℕ) [Fact p.Prime]
    (u : (padicLocalField p).valuationSubringˣ) (n : ℕ) :
    PowerSeries.HasEval
      (padicCompletedMultiplicativePrimitivePointUnitAction p u n) := by
  exact
    padicCompletedLevelPowerSeriesEval_hasEval p n
      (padicCompletedMultiplicativePrimitivePoint p n)
      (padicCompletedMultiplicativePrimitivePoint_hasEval p n)
      (padicCompletedMultiplicativeUnitEndomorphism p u)
      (padicCompletedMultiplicativeUnitEndomorphism_hasSubst p u)

end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.FiniteLevel.ChangedLevelCompositum
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# A common valued field for original and changed Lubin--Tate levels

The standard level for a uniformizer `π` and the standard level for a unit
change `uπ` both live in the fixed separable closure of the base field.  Their
compositum therefore gives a literal common overfield.  This file chooses the
complete discrete valuation supplied by the integral closure of the base
valuation ring in that compositum.

Uniqueness of valuation extension from the complete base shows that the
chosen compositum valuation extends the already chosen valuation on each
level.  The two inclusions consequently preserve valuation-ring and
maximal-ideal membership.  Their normalized additive valuations scale by the
corresponding ramification index; no equality between the two levels and no
higher-unit hypothesis is used.
-/

noncomputable section

universe u v

namespace LubinTate

open LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} [Field K]

/-- The compositum of the standard `π`-level and the standard `uπ`-level
inside the fixed separable closure. -/
abbrev standardLubinTateChangedLevelCompositumField
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  standardLubinTateLevelField hπ n ⊔
    standardLubinTateChangedLevelField hπ u n

/-- The original and changed finite levels have a finite-dimensional
compositum over the base field. -/
theorem standardLubinTateChangedLevelCompositumField_finiteDimensional
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    FiniteDimensional K
      (standardLubinTateChangedLevelCompositumField hπ u n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K L' :=
    standardLubinTateLevelField_finiteDimensional hπ' n
  exact L.finiteDimensional_sup L'

/-- The compositum is separable over the base field. -/
theorem standardLubinTateChangedLevelCompositumField_isSeparable
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra.IsSeparable K
      (standardLubinTateChangedLevelCompositumField hπ u n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let : FiniteDimensional K L :=
    standardLubinTateLevelField_finiteDimensional hπ n
  let : FiniteDimensional K L' :=
    standardLubinTateLevelField_finiteDimensional hπ' n
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let : IsGalois K L' :=
    standardLubinTateLevelField_isGalois (F := F) hπ' n
  infer_instance

/-- The compositum is Galois over the base field. -/
theorem standardLubinTateChangedLevelCompositumField_isGalois
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    IsGalois K
      (standardLubinTateChangedLevelCompositumField hπ u n) := by
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let : IsGalois K L :=
    standardLubinTateLevelField_isGalois (F := F) hπ n
  let : IsGalois K L' :=
    standardLubinTateLevelField_isGalois (F := F) hπ' n
  let : Algebra.IsSeparable K M :=
    standardLubinTateChangedLevelCompositumField_isSeparable hπ u n
  exact
    { to_isSeparable := inferInstance
      to_normal := inferInstance }

 theorem
    standardLubinTateChangedLevelCompositumCompleteDVFData_exists
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ∃ target : CompleteDVF.{u, 0}
        (standardLubinTateChangedLevelCompositumField hπ u n),
      ∃ hExt :
          F.toCompleteDVF.valuation.HasExtension target.valuation,
        letI :
            F.toCompleteDVF.valuation.HasExtension target.valuation :=
          hExt
        IsIntegralClosure target.valuationSubring F.valuationSubring
            (standardLubinTateChangedLevelCompositumField hπ u n) ∧
          degree F.toCompleteDVF.toDVF target.toDVF =
            ramificationIndex F.toCompleteDVF.toDVF target.toDVF *
              residueDegree F.toCompleteDVF.toDVF target.toDVF := by
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let : FiniteDimensional K M :=
    standardLubinTateChangedLevelCompositumField_finiteDimensional
      hπ u n
  let : Algebra.IsSeparable K M :=
    standardLubinTateChangedLevelCompositumField_isSeparable hπ u n
  exact
    exists_integralClosure_standard_fundamental_identity
      (K := K) (L := M) F.toCompleteDVF

/-- The complete discrete valuation on the common compositum selected from
the integral closure of the base valuation ring. -/
noncomputable def standardLubinTateChangedLevelCompositumCompleteDVF
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    CompleteDVF.{u, 0}
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  Classical.choose
    (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
      hπ u n)

/-- The compositum valuation extends the base valuation. -/
theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    F.toCompleteDVF.valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation :=
  Classical.choose
    (Classical.choose_spec
      (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
        hπ u n))

noncomputable instance
    standardLubinTateChangedLevelCompositumCompleteDVF_hasExtensionInstance
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    F.toCompleteDVF.valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation :=
  standardLubinTateChangedLevelCompositumCompleteDVF_hasExtension
    hπ u n

/-- The chosen compositum valuation ring is the integral closure of the base
valuation ring. -/
theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_isIntegralClosure
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    IsIntegralClosure
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring
      F.valuationSubring
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  (Classical.choose_spec
    (Classical.choose_spec
      (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
        hπ u n))).1

/-- The chosen compositum valuation satisfies the finite-extension
fundamental identity. -/
theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_fundamentalIdentity
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    let target :=
      standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
    degree F.toCompleteDVF.toDVF target.toDVF =
      ramificationIndex F.toCompleteDVF.toDVF target.toDVF *
        residueDegree F.toCompleteDVF.toDVF target.toDVF :=
  (Classical.choose_spec
    (Classical.choose_spec
      (standardLubinTateChangedLevelCompositumCompleteDVFData_exists
        hπ u n))).2

/-- Completeness of the base makes the chosen compositum valuation the unique
extension of the base valuation. -/
theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.HasUniqueValuationExtension.{u, v, u, 0, 0}
      (base := F.toCompleteDVF)
      (target :=
        standardLubinTateChangedLevelCompositumCompleteDVF hπ u n) := by
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let : FiniteDimensional K M :=
    standardLubinTateChangedLevelCompositumField_finiteDimensional
      hπ u n
  let : Algebra.IsSeparable K M :=
    standardLubinTateChangedLevelCompositumField_isSeparable hπ u n
  intro Gamma' _ v'
  exact
    (hasUniqueValuationExtension_of_finite_separable.{u, v, u, 0, 0}
      F.toCompleteDVF
      (standardLubinTateChangedLevelCompositumCompleteDVF hπ u n)) v'

/-- The same uniqueness statement after forgetting completeness. -/
theorem
    standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueDVFValuationExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u, v, u, 0, 0}
      F.toCompleteDVF.toDVF
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).toDVF :=
  standardLubinTateChangedLevelCompositumCompleteDVF_hasUniqueValuationExtension
    hπ u n

/-- The literal inclusion of the original level into the common
compositum. -/
noncomputable def standardLubinTateLevelToChangedLevelCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateLevelField hπ n →ₐ[K]
      standardLubinTateChangedLevelCompositumField hπ u n :=
  IntermediateField.inclusion le_sup_left

/-- The literal inclusion of the changed level into the common
compositum. -/
noncomputable def standardLubinTateChangedLevelToCompositum
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateChangedLevelField hπ u n →ₐ[K]
      standardLubinTateChangedLevelCompositumField hπ u n :=
  IntermediateField.inclusion le_sup_right

/-- The original-level inclusion is the ambient identity on separable-closure
elements. -/
@[simp]
theorem standardLubinTateLevelToChangedLevelCompositum_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateLevelField hπ n) :
    ((standardLubinTateLevelToChangedLevelCompositum hπ u n x :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        (x : SeparableClosure K) :=
  IntermediateField.coe_inclusion le_sup_left x

/-- The changed-level inclusion is the ambient identity on
separable-closure elements. -/
@[simp]
theorem standardLubinTateChangedLevelToCompositum_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateChangedLevelField hπ u n) :
    ((standardLubinTateChangedLevelToCompositum hπ u n x :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        (x : SeparableClosure K) :=
  IntermediateField.coe_inclusion le_sup_right x

/-- The original primitive generator has the same ambient value after
inclusion in the compositum. -/
@[simp]
theorem
    standardLubinTateLevelToChangedLevelCompositum_levelGenerator_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ((standardLubinTateLevelToChangedLevelCompositum hπ u n
          (standardLubinTateLevelGenerator hπ n) :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        chosenStandardLubinTatePrimitiveRoot hπ n := by
  simp

/-- The changed primitive generator has the same ambient value after
inclusion in the compositum. -/
@[simp]
theorem
    standardLubinTateChangedLevelToCompositum_levelGenerator_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    ((standardLubinTateChangedLevelToCompositum hπ u n
          (standardLubinTateChangedLevelGenerator hπ u n) :
        standardLubinTateChangedLevelCompositumField hπ u n) :
      SeparableClosure K) =
        chosenStandardLubinTatePrimitiveRoot
          (standardLubinTateChangedUniformizer_isUniformizer hπ u) n := by
  simp

/-- The algebra structure corresponding to the original-level inclusion. -/
@[reducible]
noncomputable def standardLubinTateLevelToChangedLevelCompositumAlgebra
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra (standardLubinTateLevelField hπ n)
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  RingHom.toAlgebra
    (standardLubinTateLevelToChangedLevelCompositum
      hπ u n).toRingHom

/-- The algebra structure corresponding to the changed-level inclusion. -/
@[reducible]
noncomputable def standardLubinTateChangedLevelToCompositumAlgebra
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    Algebra (standardLubinTateChangedLevelField hπ u n)
      (standardLubinTateChangedLevelCompositumField hπ u n) :=
  RingHom.toAlgebra
    (standardLubinTateChangedLevelToCompositum
      hπ u n).toRingHom

/-- The compositum valuation extends the chosen valuation on the original
level. -/
theorem standardLubinTateLevelToChangedLevelCompositum_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    letI : Algebra (standardLubinTateLevelField hπ n)
        (standardLubinTateChangedLevelCompositumField hπ u n) :=
      standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
    (standardLubinTateLevelCompleteDVF hπ n).valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let vcomap := target.valuation.comap (algebraMap L M)
  let : F.toCompleteDVF.valuation.HasExtension vcomap :=
    { val_isEquiv_comap := by
        rw [_root_.Valuation.isEquiv_iff_val_le_one]
        intro a
        change
          F.toCompleteDVF.valuation a ≤ 1 ↔
            target.valuation
              (algebraMap L M (algebraMap K L a)) ≤ 1
        rw [← IsScalarTower.algebraMap_apply K L M]
        exact
          (_root_.Valuation.HasExtension.val_map_le_one_iff
            (vR := F.toCompleteDVF.valuation)
            (vA := target.valuation) a).symm }
  exact
    { val_isEquiv_comap := by
        simpa only [vcomap] using
          standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension
            hπ n vcomap }

/-- The compositum valuation extends the chosen valuation on the changed
level. -/
theorem standardLubinTateChangedLevelToCompositum_hasExtension
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    letI : Algebra (standardLubinTateChangedLevelField hπ u n)
        (standardLubinTateChangedLevelCompositumField hπ u n) :=
      standardLubinTateChangedLevelToCompositumAlgebra hπ u n
    (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuation.HasExtension
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : IsScalarTower K L' M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let vcomap := target.valuation.comap (algebraMap L' M)
  let : F.toCompleteDVF.valuation.HasExtension vcomap :=
    { val_isEquiv_comap := by
        rw [_root_.Valuation.isEquiv_iff_val_le_one]
        intro a
        change
          F.toCompleteDVF.valuation a ≤ 1 ↔
            target.valuation
              (algebraMap L' M (algebraMap K L' a)) ≤ 1
        rw [← IsScalarTower.algebraMap_apply K L' M]
        exact
          (_root_.Valuation.HasExtension.val_map_le_one_iff
            (vR := F.toCompleteDVF.valuation)
            (vA := target.valuation) a).symm }
  exact
    { val_isEquiv_comap := by
        simpa only [vcomap] using
          standardLubinTateLevelCompleteDVF_hasUniqueValuationExtension
            hπ' n vcomap }

/-- The common valuation detects integrality of an original-level element
exactly as the chosen original-level valuation does. -/
theorem
    standardLubinTateLevelToChangedLevelCompositum_val_le_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateLevelField hπ n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateLevelToChangedLevelCompositum
          hπ u n x) ≤ 1 ↔
      (standardLubinTateLevelCompleteDVF hπ n).valuation x ≤ 1 := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    target.valuation (algebraMap L M x) ≤ 1 ↔
      level.valuation x ≤ 1
  exact
    _root_.Valuation.HasExtension.val_map_le_one_iff
      (vR := level.valuation) (vA := target.valuation) x

/-- The common valuation detects maximal-ideal membership of an
original-level element. -/
theorem
    standardLubinTateLevelToChangedLevelCompositum_val_lt_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateLevelField hπ n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateLevelToChangedLevelCompositum
          hπ u n x) < 1 ↔
      (standardLubinTateLevelCompleteDVF hπ n).valuation x < 1 := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    target.valuation (algebraMap L M x) < 1 ↔
      level.valuation x < 1
  exact
    _root_.Valuation.HasExtension.val_map_lt_one_iff
      (vR := level.valuation) (vA := target.valuation) x

/-- The common valuation detects integrality of a changed-level element
exactly as the chosen changed-level valuation does. -/
theorem
    standardLubinTateChangedLevelToCompositum_val_le_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateChangedLevelField hπ u n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateChangedLevelToCompositum hπ u n x) ≤ 1 ↔
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuation x ≤ 1 := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    target.valuation (algebraMap L' M x) ≤ 1 ↔
      level.valuation x ≤ 1
  exact
    _root_.Valuation.HasExtension.val_map_le_one_iff
      (vR := level.valuation) (vA := target.valuation) x

/-- The common valuation detects maximal-ideal membership of a changed-level
element. -/
theorem
    standardLubinTateChangedLevelToCompositum_val_lt_one_iff
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (x : standardLubinTateChangedLevelField hπ u n) :
    (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuation
        (standardLubinTateChangedLevelToCompositum hπ u n x) < 1 ↔
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuation x < 1 := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    target.valuation (algebraMap L' M x) < 1 ↔
      level.valuation x < 1
  exact
    _root_.Valuation.HasExtension.val_map_lt_one_iff
      (vR := level.valuation) (vA := target.valuation) x

/-- The ramification index of the original level inside the common
compositum. -/
noncomputable def
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) : ℕ := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  exact ramificationIndex level.toDVF target.toDVF

/-- The ramification index of the changed level inside the common
compositum. -/
noncomputable def
    standardLubinTateChangedLevelToCompositumRamificationIndex
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) : ℕ := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  exact ramificationIndex level.toDVF target.toDVF

/-- The valuation-ring map induced by the original-level inclusion. -/
noncomputable def
    standardLubinTateLevelToChangedLevelCompositumIntegerMap
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF hπ n).valuationSubring →+*
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  exact integerMap level.toDVF target.toDVF

/-- The valuation-ring map induced by the changed-level inclusion. -/
noncomputable def
    standardLubinTateChangedLevelToCompositumIntegerMap
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring →+*
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).valuationSubring := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  letI : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  letI : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  exact integerMap level.toDVF target.toDVF

/-- Coercion of the original-level integer map is the field inclusion. -/
@[simp]
theorem
    standardLubinTateLevelToChangedLevelCompositumIntegerMap_apply_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    (((standardLubinTateLevelToChangedLevelCompositumIntegerMap
          hπ u n a :
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring)) :
      standardLubinTateChangedLevelCompositumField hπ u n) =
        standardLubinTateLevelToChangedLevelCompositum
          hπ u n (a.val :
            standardLubinTateLevelField hπ n) := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    (((integerMap level.toDVF target.toDVF a :
      target.valuationSubring)) : M) =
        standardLubinTateLevelToChangedLevelCompositum hπ u n (a.val : L)
  rw [integerMap_apply]
  rfl

/-- Coercion of the changed-level integer map is the field inclusion. -/
@[simp]
theorem
    standardLubinTateChangedLevelToCompositumIntegerMap_apply_coe
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring) :
    (((standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n a :
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring)) :
      standardLubinTateChangedLevelCompositumField hπ u n) =
        standardLubinTateChangedLevelToCompositum
          hπ u n (a.val :
            standardLubinTateChangedLevelField hπ u n) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    (((integerMap level.toDVF target.toDVF a :
      target.valuationSubring)) : M) =
        standardLubinTateChangedLevelToCompositum hπ u n (a.val : L')
  rw [integerMap_apply]
  rfl

/-- Normalized additive valuation along the original-level inclusion scales
by its ramification index in the compositum. -/
theorem standardLubinTateLevelToChangedLevelCompositum_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        (standardLubinTateLevelToChangedLevelCompositumIntegerMap
          hπ u n a) =
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
          hπ u n •
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF
            hπ n).valuationSubring a := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap level.toDVF target.toDVF a) =
      ramificationIndex level.toDVF target.toDVF •
        IsDiscreteValuationRing.addVal level.valuationSubring a
  exact
    addVal_integerMap_eq_ramificationIndex_nsmul level target a

/-- Normalized additive valuation along the changed-level inclusion scales
by its ramification index in the compositum. -/
theorem standardLubinTateChangedLevelToCompositum_addVal
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ)
    (a :
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring) :
    IsDiscreteValuationRing.addVal
        (standardLubinTateChangedLevelCompositumCompleteDVF
          hπ u n).valuationSubring
        (standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n a) =
      standardLubinTateChangedLevelToCompositumRamificationIndex
          hπ u n •
        IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF
            (standardLubinTateChangedUniformizer_isUniformizer
              hπ u) n).valuationSubring a := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    IsDiscreteValuationRing.addVal target.valuationSubring
        (integerMap level.toDVF target.toDVF a) =
      ramificationIndex level.toDVF target.toDVF •
        IsDiscreteValuationRing.addVal level.valuationSubring a
  exact
    addVal_integerMap_eq_ramificationIndex_nsmul level target a

private theorem nat_eq_of_nsmul_enat_eq
    {a b d : ℕ} (hd : 0 < d)
    (h : a • (d : ℕ∞) = b • (d : ℕ∞)) :
    a = b := by
  have hmul :
      (a : ℕ∞) * (d : ℕ∞) = (b : ℕ∞) * (d : ℕ∞) := by
    simpa only [nsmul_eq_mul] using h
  have hmulNat := congrArg ENat.toNat hmul
  have habd : a * d = b * d := by
    simpa only [ENat.toNat_mul, ENat.toNat_natCast] using hmulNat
  exact Nat.eq_of_mul_eq_mul_right hd habd

/-- The original and changed levels have the same ramification index inside
their common compositum.

Both relative indices scale the valuation of the same base uniformizer.
That uniformizer has the common finite-level valuation
`(q - 1) * q ^ n` on either side, and its two images in the literal
compositum agree.  Positivity of the finite-level degree then permits
cancellation. -/
theorem
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex_eq
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n : ℕ) :
    standardLubinTateLevelToChangedLevelCompositumRamificationIndex
        hπ u n =
      standardLubinTateChangedLevelToCompositumRamificationIndex
        hπ u n := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L := standardLubinTateLevelField hπ n
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K L' M :=
    IsScalarTower.of_algebraMap_eq' rfl
  let d :=
    (Nat.card F.residueField - 1) *
      Nat.card F.residueField ^ n
  have holdBase :
      IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ n).valuationSubring
          (standardLubinTateLevelCoefficientHom hπ n π) =
        (d : ℕ∞) := by
    simpa only [standardLubinTateLevelCoefficientHom, d] using
      standardLubinTateUniformizerInteger_map_addVal hπ hπ n
  have hchangedBase :
      IsDiscreteValuationRing.addVal
          (standardLubinTateLevelCompleteDVF hπ' n).valuationSubring
          (standardLubinTateLevelCoefficientHom hπ' n π) =
        (d : ℕ∞) := by
    simpa only [standardLubinTateLevelCoefficientHom, d] using
      standardLubinTateUniformizerInteger_map_addVal hπ' hπ n
  have hmap :
      standardLubinTateLevelToChangedLevelCompositumIntegerMap
          hπ u n (standardLubinTateLevelCoefficientHom hπ n π) =
    standardLubinTateChangedLevelToCompositumIntegerMap
          hπ u n (standardLubinTateLevelCoefficientHom hπ' n π) := by
    apply Subtype.ext
    rw [
      standardLubinTateLevelToChangedLevelCompositumIntegerMap_apply_coe,
      standardLubinTateChangedLevelToCompositumIntegerMap_apply_coe]
    change
      algebraMap L M
          ((standardLubinTateLevelCoefficientHom hπ n π).val : L) =
        algebraMap L' M
          ((standardLubinTateLevelCoefficientHom hπ' n π).val : L')
    rw [
      standardLubinTateLevelCoefficientHom_apply,
      standardLubinTateLevelCoefficientHom_apply]
    rw [← IsScalarTower.algebraMap_apply K L M,
      ← IsScalarTower.algebraMap_apply K L' M]
  have hold :=
    standardLubinTateLevelToChangedLevelCompositum_addVal hπ u n
      (standardLubinTateLevelCoefficientHom hπ n π)
  have hchanged :=
    standardLubinTateChangedLevelToCompositum_addVal hπ u n
      (standardLubinTateLevelCoefficientHom hπ' n π)
  rw [holdBase] at hold
  rw [hchangedBase] at hchanged
  have hscaled :
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n • (d : ℕ∞) =
        standardLubinTateChangedLevelToCompositumRamificationIndex
            hπ u n • (d : ℕ∞) := by
    calc
      standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n • (d : ℕ∞) =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (standardLubinTateLevelToChangedLevelCompositumIntegerMap
              hπ u n
              (standardLubinTateLevelCoefficientHom hπ n π)) :=
        hold.symm
      _ =
          IsDiscreteValuationRing.addVal target.valuationSubring
            (standardLubinTateChangedLevelToCompositumIntegerMap
              hπ u n
              (standardLubinTateLevelCoefficientHom hπ' n π)) := by
        rw [hmap]
      _ =
          standardLubinTateChangedLevelToCompositumRamificationIndex
              hπ u n • (d : ℕ∞) :=
        hchanged
  have hdpos : 0 < d := by
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt (Finite.one_lt_card :
        1 < Nat.card F.residueField))
      (pow_pos
        (Nat.zero_lt_one.trans (Finite.one_lt_card :
          1 < Nat.card F.residueField)) n)
  exact nat_eq_of_nsmul_enat_eq hdpos hscaled

/-- Original-level maximal-ideal depth scales by the ramification index in
the compositum. -/
theorem
    standardLubinTateLevelToChangedLevelCompositumIntegerMap_mem_maximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n r : ℕ)
    {a :
      (standardLubinTateLevelCompleteDVF hπ n).valuationSubring}
    (ha :
      a ∈ (standardLubinTateLevelCompleteDVF
        hπ n).maximalIdeal ^ r) :
    standardLubinTateLevelToChangedLevelCompositumIntegerMap hπ u n a ∈
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).maximalIdeal ^
          (standardLubinTateLevelToChangedLevelCompositumRamificationIndex
            hπ u n * r) := by
  let L := standardLubinTateLevelField hπ n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L M :=
    standardLubinTateLevelToChangedLevelCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateLevelToChangedLevelCompositum_hasExtension
      hπ u n
  change
    integerMap level.toDVF target.toDVF a ∈
      target.maximalIdeal ^
        (ramificationIndex level.toDVF target.toDVF * r)
  exact
    integerMap_mem_target_maximalIdeal_pow_mul_ramificationIndex
      level target ha

/-- Changed-level maximal-ideal depth scales by the ramification index in
the compositum. -/
theorem
    standardLubinTateChangedLevelToCompositumIntegerMap_mem_maximalIdeal_pow
    {F : LocalField.{u, v} K} {π : F.valuationSubring}
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (u : F.valuationSubringˣ) (n r : ℕ)
    {a :
      (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).valuationSubring}
    (ha :
      a ∈ (standardLubinTateLevelCompleteDVF
        (standardLubinTateChangedUniformizer_isUniformizer
          hπ u) n).maximalIdeal ^ r) :
    standardLubinTateChangedLevelToCompositumIntegerMap hπ u n a ∈
      (standardLubinTateChangedLevelCompositumCompleteDVF
        hπ u n).maximalIdeal ^
          (standardLubinTateChangedLevelToCompositumRamificationIndex
            hπ u n * r) := by
  let hπ' :=
    standardLubinTateChangedUniformizer_isUniformizer hπ u
  let L' := standardLubinTateChangedLevelField hπ u n
  let M := standardLubinTateChangedLevelCompositumField hπ u n
  let level := standardLubinTateLevelCompleteDVF hπ' n
  let target :=
    standardLubinTateChangedLevelCompositumCompleteDVF hπ u n
  let : Algebra L' M :=
    standardLubinTateChangedLevelToCompositumAlgebra hπ u n
  let : level.valuation.HasExtension target.valuation :=
    standardLubinTateChangedLevelToCompositum_hasExtension hπ u n
  change
    integerMap level.toDVF target.toDVF a ∈
      target.maximalIdeal ^
        (ramificationIndex level.toDVF target.toDVF * r)
  exact
    integerMap_mem_target_maximalIdeal_pow_mul_ramificationIndex
      level target ha

end LubinTate

end

end
