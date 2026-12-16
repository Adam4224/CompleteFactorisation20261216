-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0043
public import DZ436.P0055
public import DZ436.P0071
public import DZ436.P0069
public import DZ436.P0079
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Evaluation
public import Mathlib.Topology.Algebra.LinearTopology
public import Mathlib.Topology.Algebra.Valued.WithZeroMulInt
public import Mathlib.LinearAlgebra.Dimension.Basic
public import DZ436.P0052
public import Mathlib.Logic.Small.Basic
public import Mathlib.Algebra.Field.Shrink
public import Mathlib.Topology.Instances.Shrink
public import DZ436.P0095

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.EqualCharacteristicLaurent
section


























/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/























set_option autoImplicit false

/-!
# Equal-characteristic Laurent-series input for the local-field structure classification

This file starts the equal-characteristic branch of the local-field structure classification, the local-field structure classification.  Given the Teichmuller coefficient-field section
`κ -> O_K -> K` and a uniformizer `π`, it constructs the induced evaluation
map `κ((X)) -> K` by first evaluating `κ⟦X⟧` at `X = π`, then using the
localization description `κ((X)) = κ⟦X⟧[X⁻¹]`.
-/

noncomputable section

universe u v

open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace CompleteDVF

open scoped PowerSeries LaurentSeries Filter Topology BigOperators
open Filter

variable {K : Type u} [Field K]
variable (F : ValuationTheory.DiscreteValuationField.CompleteDVF.{u, v} K)

namespace EqualCharacteristicLaurent

/-- The Teichmuller coefficient-field section `κ -> O_K` used before passing
to the fraction field. -/
abbrev coeffSubringHom [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueField →+* F.valuationSubring :=
  LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueTeichmullerRingHomOfCharP
    (F := F) p hcard

/-- The Teichmuller coefficient-field embedding `κ -> K` used in the
equal-characteristic Laurent-series branch. -/
abbrev coeffHom [Finite F.residueField] (p : ℕ) [Fact p.Prime]
    [CharP F.valuationSubring p] {n : ℕ+}
    (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    F.residueField →+* K :=
  LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueTeichmullerFieldHomOfCharP
    (F := F) p hcard

/-- The Teichmuller section is a representative system for the residue field. -/
noncomputable def teichmullerRepresentativeSystem [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    LubinTate.Valuations.residueRepresentativeSystem F where
  repr := coeffSubringHom (F := F) p hcard
  residue_repr := by
    intro a
    have hcomp :=
      LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup.residueMap_comp_residueTeichmullerRingHomOfCharP
        (F := F) p hcard
    simpa [coeffSubringHom, RingHom.comp_apply] using
      congrFun (congrArg DFunLike.coe hcomp) a
  repr_zero := by
    simp [coeffSubringHom]

/-- The field-valued coefficient embedding is the valuation-ring coefficient
section followed by the valuation-subring inclusion. -/
@[simp] theorem coeffHom_apply [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (a : F.residueField) :
    coeffHom (F := F) p hcard a =
      (coeffSubringHom (F := F) p hcard a : K) := by
  rfl

/-- The Teichmuller coefficient-field embedding is continuous when the finite
residue field is given the discrete uniformity. -/
theorem continuous_coeffHom_of_discrete [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    [UniformSpace F.residueField] [DiscreteUniformity F.residueField]
    [TopologicalSpace K] :
    Continuous (coeffHom (F := F) p hcard) :=
  continuous_of_discreteTopology

/-- The valuation-ring Teichmuller coefficient section is continuous from the
discrete residue-field topology to any topology on the valuation ring. -/
theorem continuous_coeffSubringHom_of_discrete [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    [UniformSpace F.residueField] [DiscreteUniformity F.residueField]
    [TopologicalSpace F.valuationSubring] :
    Continuous (coeffSubringHom (F := F) p hcard) :=
  continuous_of_discreteTopology

/-- A complete-DVF uniformizer is topologically nilpotent for the
range-restricted valued topology. -/
theorem uniformizer_hasEval_mrangeRestrict
    {π : F.valuationSubring}
    (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.valuation.toMonoidWithZeroHom) :=
      (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
    PowerSeries.HasEval (π : K) := by
  let Γ : Type v :=
    MonoidHom.mrange F.valuation.toMonoidWithZeroHom
  let : Valued K Γ := (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F)
  have : IsCyclic Γˣ := by
    simpa [Γ] using
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_units_isCyclic F
  have : MulArchimedean Γ :=
    _root_.LocalFieldTheory.DiscreteValuationField.WithZeroValuation.units_isCyclic_mulArchimedean Γ
  have hπ_lt :
      (Valued.v : _root_.Valuation K Γ) (π : K) < 1 := by
    change _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F (π : K) < (1 : Γ)
    rw [← Subtype.coe_lt_coe]
    simpa [Γ, _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict] using hπ.val_lt_one
  exact Valued.tendsto_zero_pow_of_v_lt_one hπ_lt

/-- The maximal-ideal adic topology on the valuation ring is linear. -/
private theorem valuationSubring_isLinearTopology_adic :
    letI : TopologicalSpace F.valuationSubring := F.maximalIdeal.adicTopology
    IsLinearTopology F.valuationSubring F.valuationSubring := by
  let : TopologicalSpace F.valuationSubring := F.maximalIdeal.adicTopology
  exact
    IsLinearTopology.mk_of_hasBasis F.valuationSubring
      (Ideal.hasBasis_nhds_zero_adic F.maximalIdeal)

/-- The `WithIdeal` adic topology on the valuation ring is linear. -/
 theorem valuationSubring_isLinearTopology_withIdeal :
    letI : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
    IsLinearTopology F.valuationSubring F.valuationSubring := by
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  exact valuationSubring_isLinearTopology_adic (F := F)

/-- The valuation ring is complete for its maximal-ideal adic topology. -/
 theorem valuationSubring_completeSpace_withIdeal :
    letI : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
    CompleteSpace F.valuationSubring := by
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  have hadic : IsAdic F.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp F.isAdicComplete).1

/-- The valuation ring is Hausdorff for its maximal-ideal adic topology. -/
 theorem valuationSubring_t2Space_withIdeal :
    letI : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
    T2Space F.valuationSubring := by
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  have hadic : IsAdic F.maximalIdeal := rfl
  exact (hadic.isAdicComplete_iff.mp F.isAdicComplete).2

/-- A complete-DVF uniformizer is topologically nilpotent in the valuation
ring for the maximal-ideal adic topology. -/
theorem uniformizer_hasEval_valuationSubring_withIdeal
    {π : F.valuationSubring}
    (hπ : F.valuation.IsUniformizer (π : K)) :
    letI : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
    PowerSeries.HasEval π := by
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  change Filter.Tendsto (fun m : ℕ => π ^ m) Filter.atTop
    (nhds (0 : F.valuationSubring))
  refine (F.maximalIdeal.hasBasis_nhds_zero_adic).tendsto_right_iff.2 ?_
  intro n _
  refine Filter.eventually_atTop.2 ⟨n, fun m hm => ?_⟩
  have hπmem : π ∈ F.maximalIdeal :=
    F.uniformizer_mem_maximalIdeal hπ
  have hpow : π ^ m ∈ F.maximalIdeal ^ m :=
    Ideal.pow_mem_pow hπmem m
  exact Ideal.pow_le_pow_right hm hpow

/-- Evaluation of power series into the valuation ring through the
Teichmuller coefficient section, sending `X` to a chosen uniformizer. -/
noncomputable def powerSeriesEvalSubringHom [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    F.residueField⟦X⟧ →+* F.valuationSubring :=
  PowerSeries.eval₂Hom hcoeff hπeval

/--
Establishes the identity `powerSeriesEvalSubringHom (F := F) p hcard π hcoeff hπeval
(PowerSeries.C a) = coeffSubringHom (F := F) p hcard a`.
-/
@[simp] theorem powerSeriesEvalSubringHom_C [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) (a : F.residueField) :
    powerSeriesEvalSubringHom (F := F) p hcard π hcoeff hπeval
        (PowerSeries.C a) =
      coeffSubringHom (F := F) p hcard a := by
  have hfun :
      ⇑(PowerSeries.eval₂Hom hcoeff hπeval) =
        PowerSeries.eval₂ (coeffSubringHom (F := F) p hcard) π :=
    PowerSeries.coe_eval₂Hom hcoeff hπeval
  have happ := congrFun hfun (PowerSeries.C a)
  simpa [powerSeriesEvalSubringHom, PowerSeries.eval₂_C] using happ

/--
Establishes the identity `powerSeriesEvalSubringHom (F := F) p hcard π hcoeff hπeval PowerSeries.X
= π`.
-/
@[simp] theorem powerSeriesEvalSubringHom_X [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    powerSeriesEvalSubringHom (F := F) p hcard π hcoeff hπeval
        PowerSeries.X =
      π := by
  have hfun :
      ⇑(PowerSeries.eval₂Hom hcoeff hπeval) =
        PowerSeries.eval₂ (coeffSubringHom (F := F) p hcard) π :=
    PowerSeries.coe_eval₂Hom hcoeff hπeval
  have happ := congrFun hfun PowerSeries.X
  simpa [powerSeriesEvalSubringHom, PowerSeries.eval₂_X] using happ

/-- The valuation-ring evaluation composed with the inclusion `O_K -> K`. -/
noncomputable def powerSeriesEvalHom [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    F.residueField⟦X⟧ →+* K :=
  F.valuation.valuationSubring.subtype.comp
    (powerSeriesEvalSubringHom (F := F) p hcard π hcoeff hπeval)

/--
Establishes the identity `powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval (PowerSeries.C a) =
coeffHom (F := F) p hcard a`.
-/
@[simp] theorem powerSeriesEvalHom_C [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) (a : F.residueField) :
    powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval
        (PowerSeries.C a) =
      coeffHom (F := F) p hcard a := by
  have hsub :=
    powerSeriesEvalSubringHom_C
      (F := F) p hcard π hcoeff hπeval a
  exact congrArg F.valuation.valuationSubring.subtype hsub

/--
Establishes the identity `powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval PowerSeries.X = (π :
K)`.
-/
@[simp] theorem powerSeriesEvalHom_X [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval
        PowerSeries.X =
      (π : K) := by
  have hsub :=
    powerSeriesEvalSubringHom_X
      (F := F) p hcard π hcoeff hπeval
  exact congrArg F.valuation.valuationSubring.subtype hsub

/--
Proves that the specified element is a unit: `IsUnit (powerSeriesEvalHom (F := F) p hcard π hcoeff
hπeval PowerSeries.X)`.
-/
theorem powerSeriesEvalHom_X_isUnit [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    IsUnit
      (powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval
        PowerSeries.X) := by
  simpa using
    (isUnit_iff_ne_zero.mpr hπ.ne_zero : IsUnit (π : K))

/-- The Laurent-series evaluation map `κ((X)) -> K` attached to the
Teichmuller coefficient field and the chosen uniformizer. -/
noncomputable def laurentSeriesEvalHom [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    F.residueField⸨X⸩ →+* K :=
  IsLocalization.Away.lift
    (S := F.residueField⸨X⸩)
    (P := K)
    (x := (PowerSeries.X : F.residueField⟦X⟧))
    (g := powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval)
    (powerSeriesEvalHom_X_isUnit
      (F := F) p hcard π hπ hcoeff hπeval)

/--
Establishes the identity `(laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval).comp
(algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) = powerSeriesEvalHom (F := F) p hcard π hcoeff
hπeval`.
-/
theorem laurentSeriesEvalHom_comp_powerSeries [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    (laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval).comp
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) =
      powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval := by
  exact
    IsLocalization.Away.lift_comp
      (S := F.residueField⸨X⸩)
      (P := K)
      (x := (PowerSeries.X : F.residueField⟦X⟧))
      (g := powerSeriesEvalHom (F := F) p hcard π hcoeff hπeval)
      (powerSeriesEvalHom_X_isUnit
        (F := F) p hcard π hπ hcoeff hπeval)

/--
Establishes the identity `laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩ (PowerSeries.C a)) = coeffHom (F := F) p hcard a`.
-/
@[simp] theorem laurentSeriesEvalHom_algebraMap_C
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) (a : F.residueField) :
    laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.C a)) =
      coeffHom (F := F) p hcard a := by
  change
    ((laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval).comp
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩))
        (PowerSeries.C a) =
      coeffHom (F := F) p hcard a
  rw [laurentSeriesEvalHom_comp_powerSeries, powerSeriesEvalHom_C]

/--
Establishes the identity `laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩ (PowerSeries.X : F.residueField⟦X⟧)) = (π : K)`.
-/
@[simp] theorem laurentSeriesEvalHom_algebraMap_X
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.X : F.residueField⟦X⟧)) =
      (π : K) := by
  change
    ((laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval).comp
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩))
        (PowerSeries.X : F.residueField⟦X⟧) =
      (π : K)
  rw [laurentSeriesEvalHom_comp_powerSeries, powerSeriesEvalHom_X]

/-- The algebra structure on `K` induced by the Laurent-series evaluation map.
This is the base algebra for the remaining finite-dimensionality step. -/
@[reducible] noncomputable def laurentSeriesAlgebra [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) :
    Algebra F.residueField⸨X⸩ K :=
  RingHom.toAlgebra
    (laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval)

/--
Under the Laurent-series algebra structure, the algebra map evaluates a series through
`laurentSeriesEvalHom`.
-/
theorem algebraMap_laurentSeriesAlgebra_apply
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K))
    [UniformSpace F.residueField] [IsUniformAddGroup F.residueField]
    [IsTopologicalSemiring F.residueField]
    [UniformSpace F.valuationSubring] [IsUniformAddGroup F.valuationSubring]
    [T2Space F.valuationSubring] [CompleteSpace F.valuationSubring]
    [IsTopologicalRing F.valuationSubring]
    [IsLinearTopology F.valuationSubring F.valuationSubring]
    (hcoeff : Continuous (coeffSubringHom (F := F) p hcard))
    (hπeval : PowerSeries.HasEval π) (x : F.residueField⸨X⸩) :
    letI : Algebra F.residueField⸨X⸩ K :=
      laurentSeriesAlgebra
        (F := F) p hcard π hπ hcoeff hπeval
    algebraMap F.residueField⸨X⸩ K x =
      laurentSeriesEvalHom (F := F) p hcard π hπ hcoeff hπeval x := by
  rfl

/-- The adic valuation-ring power-series evaluation with all topology
instances supplied from the complete-DVF structure. -/
noncomputable def adicPowerSeriesEvalSubringHom
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) :
    F.residueField⟦X⟧ →+* F.valuationSubring := by
  letI : UniformSpace F.residueField := ⊥
  haveI : DiscreteUniformity F.residueField := inferInstance
  haveI : IsUniformAddGroup F.residueField :=
    inferInstance
  letI : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  haveI : IsLinearTopology F.valuationSubring F.valuationSubring :=
    valuationSubring_isLinearTopology_withIdeal (F := F)
  haveI : CompleteSpace F.valuationSubring :=
    valuationSubring_completeSpace_withIdeal (F := F)
  haveI : T2Space F.valuationSubring :=
    valuationSubring_t2Space_withIdeal (F := F)
  exact
    powerSeriesEvalSubringHom (F := F) p hcard π
      (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
      (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ)

/-- The `π`-adic power-series evaluation onto the valuation ring is
surjective.  This is the complete-DVR coefficient expansion, using the
Teichmuller representatives as digits. -/
theorem adicPowerSeriesEvalSubringHom_surjective
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) :
    Function.Surjective
      (adicPowerSeriesEvalSubringHom (F := F) p hcard π hπ) := by
  let : UniformSpace F.residueField := ⊥
  have : DiscreteUniformity F.residueField := inferInstance
  have : IsUniformAddGroup F.residueField := inferInstance
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  have : IsLinearTopology F.valuationSubring F.valuationSubring :=
    valuationSubring_isLinearTopology_withIdeal (F := F)
  have : CompleteSpace F.valuationSubring :=
    valuationSubring_completeSpace_withIdeal (F := F)
  have : T2Space F.valuationSubring :=
    valuationSubring_t2Space_withIdeal (F := F)
  intro u
  let R := teichmullerRepresentativeSystem (F := F) p hcard
  let f : F.residueField⟦X⟧ :=
    PowerSeries.mk fun d =>
      F.residueMap
        (LubinTate.Valuations.remainder F R π hπ u d)
  let term : ℕ → F.valuationSubring := fun d =>
    coeffSubringHom (F := F) p hcard (PowerSeries.coeff d f) * π ^ d
  have hterm : ∀ d : ℕ,
      term d =
        LubinTate.Valuations.coeff F R π hπ u d * π ^ d := by
    intro d
    simp [term, f, R, teichmullerRepresentativeSystem,
      LubinTate.Valuations.coeff]
  have hpartial : ∀ N : ℕ,
      (∑ d ∈ Finset.range N, term d) =
        LubinTate.Valuations.partialSum F R π hπ u N := by
    intro N
    induction N with
    | zero =>
        simp [term, LubinTate.Valuations.partialSum]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, hterm N]
        simp [LubinTate.Valuations.partialSum]
  have hhas :
      HasSum term
        (PowerSeries.eval₂ (coeffSubringHom (F := F) p hcard) π f) := by
    simpa [term] using
      PowerSeries.hasSum_eval₂
        (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
        (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ) f
  have htend_eval :
      Filter.Tendsto
        (fun N => LubinTate.Valuations.partialSum F R π hπ u N)
        Filter.atTop
        (nhds (PowerSeries.eval₂ (coeffSubringHom (F := F) p hcard) π f)) := by
    exact hhas.tendsto_sum_nat.congr'
      (Filter.Eventually.of_forall fun N => hpartial N)
  have htend_u :
      Filter.Tendsto
        (fun N => LubinTate.Valuations.partialSum F R π hπ u N)
        Filter.atTop (nhds u) := by
    have hwrapped :=
      LubinTate.Valuations.partialSum_tendsto_adic F R π hπ u
    have hunderlying :=
      WithTopology.tendsto_nhds_iff.mp hwrapped
    simpa [R] using hunderlying
  have heval_eq_u :
      PowerSeries.eval₂ (coeffSubringHom (F := F) p hcard) π f = u :=
    tendsto_nhds_unique htend_eval htend_u
  have hevalHom_eq_u :
      (PowerSeries.eval₂Hom
        (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
        (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ)) f = u := by
    have hfun :=
      PowerSeries.coe_eval₂Hom
        (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
        (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ)
    rw [congrFun hfun f]
    exact heval_eq_u
  refine ⟨f, ?_⟩
  simpa [adicPowerSeriesEvalSubringHom, powerSeriesEvalSubringHom] using
    hevalHom_eq_u

/-- The adic Laurent-series evaluation with all topology instances supplied
from the complete-DVF structure. -/
noncomputable def adicLaurentSeriesEvalHom
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) :
    F.residueField⸨X⸩ →+* K := by
  letI : UniformSpace F.residueField := ⊥
  haveI : DiscreteUniformity F.residueField := inferInstance
  haveI : IsUniformAddGroup F.residueField :=
    inferInstance
  letI : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  haveI : IsLinearTopology F.valuationSubring F.valuationSubring :=
    valuationSubring_isLinearTopology_withIdeal (F := F)
  haveI : CompleteSpace F.valuationSubring :=
    valuationSubring_completeSpace_withIdeal (F := F)
  haveI : T2Space F.valuationSubring :=
    valuationSubring_t2Space_withIdeal (F := F)
  exact
    laurentSeriesEvalHom (F := F) p hcard π hπ
      (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
      (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ)

/--
Establishes the identity `adicLaurentSeriesEvalHom (F := F) p hcard π hπ (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩ (PowerSeries.C a)) = coeffHom (F := F) p hcard a`.
-/
@[simp] theorem adicLaurentSeriesEvalHom_algebraMap_C
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) (a : F.residueField) :
    adicLaurentSeriesEvalHom (F := F) p hcard π hπ
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.C a)) =
      coeffHom (F := F) p hcard a := by
  let : UniformSpace F.residueField := ⊥
  have : DiscreteUniformity F.residueField := inferInstance
  have : IsUniformAddGroup F.residueField :=
    inferInstance
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  have : IsLinearTopology F.valuationSubring F.valuationSubring :=
    valuationSubring_isLinearTopology_withIdeal (F := F)
  have : CompleteSpace F.valuationSubring :=
    valuationSubring_completeSpace_withIdeal (F := F)
  have : T2Space F.valuationSubring :=
    valuationSubring_t2Space_withIdeal (F := F)
  simpa [adicLaurentSeriesEvalHom] using
    laurentSeriesEvalHom_algebraMap_C
      (F := F) p hcard π hπ
      (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
      (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ) a

/--
Establishes the identity `adicLaurentSeriesEvalHom (F := F) p hcard π hπ (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩ (PowerSeries.X : F.residueField⟦X⟧)) = (π : K)`.
-/
@[simp] theorem adicLaurentSeriesEvalHom_algebraMap_X
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) :
    adicLaurentSeriesEvalHom (F := F) p hcard π hπ
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.X : F.residueField⟦X⟧)) =
      (π : K) := by
  let : UniformSpace F.residueField := ⊥
  have : DiscreteUniformity F.residueField := inferInstance
  have : IsUniformAddGroup F.residueField :=
    inferInstance
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  have : IsLinearTopology F.valuationSubring F.valuationSubring :=
    valuationSubring_isLinearTopology_withIdeal (F := F)
  have : CompleteSpace F.valuationSubring :=
    valuationSubring_completeSpace_withIdeal (F := F)
  have : T2Space F.valuationSubring :=
    valuationSubring_t2Space_withIdeal (F := F)
  simpa [adicLaurentSeriesEvalHom] using
    laurentSeriesEvalHom_algebraMap_X
      (F := F) p hcard π hπ
      (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
      (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ)

/--
Establishes the identity `(adicLaurentSeriesEvalHom (F := F) p hcard π hπ).comp (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩) = F.valuation.valuationSubring.subtype.comp
(adicPowerSeriesEvalSubringHom (F := F) p hcard π hπ)`.
-/
theorem adicLaurentSeriesEvalHom_comp_powerSeries
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) :
    (adicLaurentSeriesEvalHom (F := F) p hcard π hπ).comp
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩) =
      F.valuation.valuationSubring.subtype.comp
        (adicPowerSeriesEvalSubringHom (F := F) p hcard π hπ) := by
  let : UniformSpace F.residueField := ⊥
  have : DiscreteUniformity F.residueField := inferInstance
  have : IsUniformAddGroup F.residueField := inferInstance
  let : WithIdeal F.valuationSubring := { i := F.maximalIdeal }
  have : IsLinearTopology F.valuationSubring F.valuationSubring :=
    valuationSubring_isLinearTopology_withIdeal (F := F)
  have : CompleteSpace F.valuationSubring :=
    valuationSubring_completeSpace_withIdeal (F := F)
  have : T2Space F.valuationSubring :=
    valuationSubring_t2Space_withIdeal (F := F)
  simpa [adicLaurentSeriesEvalHom, adicPowerSeriesEvalSubringHom,
    powerSeriesEvalHom] using
    laurentSeriesEvalHom_comp_powerSeries
      (F := F) p hcard π hπ
      (continuous_coeffSubringHom_of_discrete (F := F) p hcard)
      (uniformizer_hasEval_valuationSubring_withIdeal (F := F) hπ)

/-- The equal-characteristic Laurent-series evaluation is onto the field. -/
theorem adicLaurentSeriesEvalHom_surjective
    [Finite F.residueField]
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.valuation.IsUniformizer (π : K)) :
    Function.Surjective
      (adicLaurentSeriesEvalHom (F := F) p hcard π hπ) := by
  intro x
  by_cases hx : x = 0
  · refine ⟨0, ?_⟩
    simp [hx]
  rcases LubinTate.Valuations.exists_laurent_unit F π hπ hx with
    ⟨m, u, _hu, hx_eq⟩
  rcases adicPowerSeriesEvalSubringHom_surjective
      (F := F) p hcard π hπ u with
    ⟨f, hf⟩
  let Xls : F.residueField⸨X⸩ :=
    algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
      (PowerSeries.X : F.residueField⟦X⟧)
  let y : F.residueField⸨X⸩ :=
    Xls ^ m *
      algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩ f
  refine ⟨y, ?_⟩
  have hcomp :=
    congrFun
      (congrArg DFunLike.coe
        (adicLaurentSeriesEvalHom_comp_powerSeries
          (F := F) p hcard π hπ)) f
  have hX :
      adicLaurentSeriesEvalHom (F := F) p hcard π hπ Xls = (π : K) := by
    simpa [Xls] using
      adicLaurentSeriesEvalHom_algebraMap_X
        (F := F) p hcard π hπ
  have hpow :
      adicLaurentSeriesEvalHom (F := F) p hcard π hπ (Xls ^ m) =
        (π : K) ^ m := by
    rw [map_zpow₀, hX]
  have halg :
      adicLaurentSeriesEvalHom (F := F) p hcard π hπ
          (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩ f) =
        (u : K) := by
    exact hcomp.trans (congrArg F.valuation.valuationSubring.subtype hf)
  calc
    adicLaurentSeriesEvalHom (F := F) p hcard π hπ y
        =
          (π : K) ^ m * (u : K) := by
            change
              adicLaurentSeriesEvalHom (F := F) p hcard π hπ
                  (Xls ^ m *
                    algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩ f) =
                (π : K) ^ m * (u : K)
            rw [map_mul, hpow, halg]
    _ = x := hx_eq.symm

end EqualCharacteristicLaurent
end CompleteDVF

/-- If the structure map of an algebra over a field is onto, the algebra is
one-dimensional as a vector space over the base. -/
theorem finiteDimensional_of_surjective_algebraMap
    (E L : Type u) [Field E] [Field L] [Algebra E L]
    (hsurj : Function.Surjective (algebraMap E L)) :
    FiniteDimensional E L := by
  exact
    FiniteDimensional.of_surjective (Algebra.linearMap E L) <| by
      simpa [Algebra.coe_linearMap] using hsurj

namespace LocalField

open scoped PowerSeries LaurentSeries Filter Topology BigOperators

variable {K : Type u} [Field K]
variable (F : LocalField.{u, v} K)

/-- The image in `K` of the equal-characteristic Laurent-series evaluation.
This is the candidate base field for the converse direction of the local-field structure classification. -/
noncomputable def laurentImageSubfield
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    Subfield K :=
  (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
    (F := F.toCompleteDVF) p hcard π hπ).fieldRange

/--
Establishes the membership statement
`CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom (F := F.toCompleteDVF) p hcard π
hπ x ∈ F.laurentImageSubfield p hcard π hπ`.
-/
theorem adicLaurentSeriesEval_mem_laurentImageSubfield
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (x : F.residueField⸨X⸩) :
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
        (F := F.toCompleteDVF) p hcard π hπ x ∈
      F.laurentImageSubfield p hcard π hπ :=
  RingHom.mem_fieldRange_self
    (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
      (F := F.toCompleteDVF) p hcard π hπ) x

/-- Establishes the identity `F.laurentImageSubfield p hcard π hπ = ⊤`. -/
theorem laurentImageSubfield_eq_top
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    F.laurentImageSubfield p hcard π hπ = ⊤ := by
  ext x
  constructor
  · intro _hx
    trivial
  · intro _hx
    rcases _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_surjective
        (F := F.toCompleteDVF) p hcard π hπ x with
      ⟨y, hy⟩
    exact (RingHom.mem_fieldRange).2 ⟨y, hy⟩

/-- The Laurent-series field is identified with its image in `K`. -/
noncomputable def laurentSeriesEquivLaurentImageSubfield
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    F.residueField⸨X⸩ ≃+*
      F.laurentImageSubfield p hcard π hπ :=
  RingHom.rangeRestrictFieldEquiv
    (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
      (F := F.toCompleteDVF) p hcard π hπ)

/--
Establishes the identity `((F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ x :
F.laurentImageSubfield p hcard π hπ) : K) =
CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom (F := F.toCompleteDVF) p hcard π
hπ x`.
-/
@[simp] theorem laurentSeriesEquivLaurentImageSubfield_apply_coe
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (x : F.residueField⸨X⸩) :
    ((F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ x :
        F.laurentImageSubfield p hcard π hπ) : K) =
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom
        (F := F.toCompleteDVF) p hcard π hπ x := by
  rfl

/--
Establishes the identity `((F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩ (PowerSeries.C a)) : F.laurentImageSubfield p hcard π hπ) : K)
= CompleteDVF.EqualCharacteristicLaurent.coeffHom (F := F.toCompleteDVF) p hcard a`.
-/
@[simp] theorem laurentSeriesEquivLaurentImageSubfield_algebraMap_C
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K))
    (a : F.residueField) :
    ((F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.C a)) :
        F.laurentImageSubfield p hcard π hπ) : K) =
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.coeffHom
        (F := F.toCompleteDVF) p hcard a := by
  simpa using
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_algebraMap_C
      (F := F.toCompleteDVF) p hcard π hπ a

/--
Establishes the identity `((F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ (algebraMap
F.residueField⟦X⟧ F.residueField⸨X⸩ (PowerSeries.X : F.residueField⟦X⟧)) : F.laurentImageSubfield
p hcard π hπ) : K) = (π : K)`.
-/
@[simp] theorem laurentSeriesEquivLaurentImageSubfield_algebraMap_X
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    ((F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ
        (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
          (PowerSeries.X : F.residueField⟦X⟧)) :
        F.laurentImageSubfield p hcard π hπ) : K) =
      (π : K) := by
  simpa using
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.EqualCharacteristicLaurent.adicLaurentSeriesEvalHom_algebraMap_X
      (F := F.toCompleteDVF) p hcard π hπ

/-- The image base field is nontrivially normed by the norm induced from the
range-restricted valuation topology on `K`. -/
@[implicit_reducible]
noncomputable def laurentImageSubfield_nontriviallyNormedField
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
    letI : NontriviallyNormedField K :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    NontriviallyNormedField
      (F.laurentImageSubfield p hcard π hπ) := by
  let Γ : Type v :=
    MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom
  letI : Valued K Γ := ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
  haveI : (Valued.v : _root_.Valuation K Γ).RankOne := by
    change
      (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
        F.toCompleteDVF).RankOne
    exact
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_rankOne
        F.toCompleteDVF
  letI : NontriviallyNormedField K :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  let piSub : F.laurentImageSubfield p hcard π hπ :=
    F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ
      (algebraMap F.residueField⟦X⟧ F.residueField⸨X⸩
        (PowerSeries.X : F.residueField⟦X⟧))
  have hpiSub_coe : (piSub : K) = (π : K) := by
    simpa [piSub] using
      F.laurentSeriesEquivLaurentImageSubfield_algebraMap_X
        p hcard π hπ
  refine NontriviallyNormedField.ofNormNeOne ?_
  refine ⟨piSub, ?_, ?_⟩
  · intro hzero
    have hzeroK : (piSub : K) = 0 := by
      simpa using congrArg Subtype.val hzero
    rw [hpiSub_coe] at hzeroK
    exact hπ.ne_zero hzeroK
  · have hπ_lt_one :
        _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict F.toCompleteDVF (π : K) < 1 := by
      rw [← Subtype.coe_lt_coe]
      simpa [Γ, _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_apply] using hπ.val_lt_one
    have hπ_norm_lt_one_K : ‖(π : K)‖ < 1 := by
      simpa [_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued] using
        (Valued.toNormedField.norm_lt_one_iff
          (x := (π : K))).2 hπ_lt_one
    have hπ_norm_lt_one : ‖piSub‖ < 1 := by
      change ‖(piSub : K)‖ < 1
      simpa [hpiSub_coe] using hπ_norm_lt_one_K
    exact ne_of_lt hπ_norm_lt_one

/-- The ambient local field is a normed algebra over the Laurent image base. -/
@[implicit_reducible]
noncomputable def laurentImageSubfield_normedAlgebra
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
    letI : NontriviallyNormedField K :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    letI : NontriviallyNormedField
        (F.laurentImageSubfield p hcard π hπ) :=
      F.laurentImageSubfield_nontriviallyNormedField p hcard π hπ
    NormedAlgebra (F.laurentImageSubfield p hcard π hπ) K := by
  let Γ : Type v :=
    MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom
  letI : Valued K Γ := ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
  letI : NontriviallyNormedField K :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  letI : NontriviallyNormedField
      (F.laurentImageSubfield p hcard π hπ) :=
    F.laurentImageSubfield_nontriviallyNormedField p hcard π hπ
  exact
    { (inferInstance :
        Algebra (F.laurentImageSubfield p hcard π hπ) K) with
      norm_smul_le := fun a x => by
        change ‖(a : K) * x‖ ≤ ‖(a : K)‖ * ‖x‖
        exact norm_mul_le (a : K) x }

/-- The local field is finite-dimensional over the image of the Laurent-series
base field. -/
theorem finiteDimensional_over_laurentImageSubfield
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    letI : Valued K
        (MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom) :=
      ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
    letI : NontriviallyNormedField K :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    letI : NontriviallyNormedField
        (F.laurentImageSubfield p hcard π hπ) :=
      F.laurentImageSubfield_nontriviallyNormedField p hcard π hπ
    letI : NormedAlgebra
        (F.laurentImageSubfield p hcard π hπ) K :=
      F.laurentImageSubfield_normedAlgebra p hcard π hπ
    FiniteDimensional (F.laurentImageSubfield p hcard π hπ) K := by
  let Γ : Type v :=
    MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom
  let : Valued K Γ := ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
  let : NontriviallyNormedField K :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  let : NontriviallyNormedField
      (F.laurentImageSubfield p hcard π hπ) :=
    F.laurentImageSubfield_nontriviallyNormedField p hcard π hπ
  let : NormedAlgebra
      (F.laurentImageSubfield p hcard π hπ) K :=
    F.laurentImageSubfield_normedAlgebra p hcard π hπ
  have htop : F.laurentImageSubfield p hcard π hπ = ⊤ :=
    F.laurentImageSubfield_eq_top p hcard π hπ
  have hsurj :
      Function.Surjective
        (algebraMap (F.laurentImageSubfield p hcard π hπ) K) := by
    intro x
    have hxmem : x ∈ F.laurentImageSubfield p hcard π hπ := by
      rw [htop]
      trivial
    exact ⟨⟨x, hxmem⟩, rfl⟩
  exact
    finiteDimensional_of_surjective_algebraMap
      (F.laurentImageSubfield p hcard π hπ) K hsurj

/-- The actual Laurent-series base acts on `K` through the image subfield. -/
@[reducible] noncomputable def laurentSeriesAlgebra
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    Algebra F.residueField⸨X⸩ K :=
  RingHom.toAlgebra
    ((F.laurentImageSubfield p hcard π hπ).subtype.comp
      (F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ :
        F.residueField⸨X⸩ →+*
          F.laurentImageSubfield p hcard π hπ))

/--
The Laurent-series algebra map is the series equivalence followed by inclusion of the Laurent
image subfield.
-/
theorem laurentSeriesAlgebra_algebraMap
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    letI : Algebra F.residueField⸨X⸩ K :=
      F.laurentSeriesAlgebra p hcard π hπ
    algebraMap F.residueField⸨X⸩ K =
      (F.laurentImageSubfield p hcard π hπ).subtype.comp
        (F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ :
          F.residueField⸨X⸩ →+*
            F.laurentImageSubfield p hcard π hπ) := by
  rfl

/-- The local field is finite-dimensional over the actual Laurent-series
base field. -/
theorem finiteDimensional_over_laurentSeries
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ))
    (π : F.valuationSubring)
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K)) :
    letI : Algebra F.residueField⸨X⸩ K :=
      F.laurentSeriesAlgebra p hcard π hπ
    FiniteDimensional F.residueField⸨X⸩ K := by
  let : Algebra F.residueField⸨X⸩ K :=
    F.laurentSeriesAlgebra p hcard π hπ
  let Γ : Type v :=
    MonoidHom.mrange F.toCompleteDVF.valuation.toMonoidWithZeroHom
  let : Valued K Γ := ((_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF))
  let : NontriviallyNormedField K :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
  let : NontriviallyNormedField
      (F.laurentImageSubfield p hcard π hπ) :=
    F.laurentImageSubfield_nontriviallyNormedField p hcard π hπ
  let : NormedAlgebra
      (F.laurentImageSubfield p hcard π hπ) K :=
    F.laurentImageSubfield_normedAlgebra p hcard π hπ
  have : FiniteDimensional
      (F.laurentImageSubfield p hcard π hπ) K :=
    F.finiteDimensional_over_laurentImageSubfield p hcard π hπ
  have hcompat :
      (algebraMap (F.laurentImageSubfield p hcard π hπ) K).comp
          (F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ :
            F.residueField⸨X⸩ →+*
              F.laurentImageSubfield p hcard π hπ) =
        (RingEquiv.refl K).toRingHom.comp
          (algebraMap F.residueField⸨X⸩ K) := by
    ext x
    rfl
  have hrank :
      Module.rank F.residueField⸨X⸩ K =
        Module.rank (F.laurentImageSubfield p hcard π hπ) K := by
    simpa using
      (Algebra.rank_eq_of_equiv_equiv
        (F.laurentSeriesEquivLaurentImageSubfield p hcard π hπ)
        (RingEquiv.refl K) hcompat)
  exact
    FiniteDimensional.of_rank_eq_nat
      (n := Module.finrank
        (F.laurentImageSubfield p hcard π hπ) K) <| by
        simpa [Module.finrank_eq_rank'] using hrank

/-- The local-field structure classification, equal-characteristic converse branch: after choosing a
uniformizer and the finite residue field as coefficient field, `K` is
finite-dimensional over `κ((X))`. -/
theorem equalCharacteristic_exists_laurent_finiteExtension
    (p : ℕ) [Fact p.Prime] [CharP F.valuationSubring p]
    {n : ℕ+} (hcard : Nat.card F.residueField = p ^ (n : ℕ)) :
    ∃ π : F.valuationSubring,
      ∃ _hπ : F.toCompleteDVF.valuation.IsUniformizer (π : K),
        ∃ hAlg : Algebra F.residueField⸨X⸩ K,
          letI : Algebra F.residueField⸨X⸩ K := hAlg
          FiniteDimensional F.residueField⸨X⸩ K := by
  rcases F.exists_uniformizer with ⟨π, hπ⟩
  exact
    ⟨π, hπ, F.laurentSeriesAlgebra p hcard π hπ,
      F.finiteDimensional_over_laurentSeries p hcard π hπ⟩

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.Small
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# The carrier of a nonarchimedean local field is universe-small

The integer ring injects into the sequence of its finite quotients by powers
of the maximal ideal.  Its fraction field is therefore also small enough to
be represented in `Type 0`.  No countability of the field itself is asserted.
-/

noncomputable section

namespace LocalFieldTheory

open ValuationTheory.DiscreteValuationField
open ValuativeRel

universe u

/-- A local field in any universe has a carrier equivalent to a type in
`Type 0`. -/
theorem nonarchimedeanLocalField_small
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Small.{0} K := by
  let F : CompleteDVF.{u, u} K := localCompleteDVF K
  let O := F.valuationSubring
  let I := F.maximalIdeal
  let : Finite F.residueField := by
    change Finite 𝓀[K]
    infer_instance
  let : IsAdicComplete I O := F.isAdicComplete
  have hO : Small.{0} O := by
    let f : O → (∀ n : ℕ, O ⧸ I ^ n) :=
      fun x n => Ideal.Quotient.mk (I ^ n) x
    have hf : Function.Injective f := by
      intro x y h
      apply (IsHausdorff.eq_iff_smodEq (I := I)).2
      intro n
      simpa [f, Ideal.Quotient.mk_eq_mk_iff_sub_mem, SModEq] using congrFun h n
    exact small_of_injective hf
  let : Small.{0} O := hO
  let : IsFractionRing O K := F.toDVF.valuationSubring_isFractionRing
  apply small_of_surjective
    (f := fun p : O × O => (algebraMap O K p.1) / (algebraMap O K p.2))
  intro x
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective O x
  exact ⟨(a, b), hab⟩

end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Transporting local-field structures to a small representative

This file records the valuation and topology on the `Type 0` representative
of an arbitrary-universe nonarchimedean local field.
-/

noncomputable section

namespace LocalFieldTheory

open ValuativeRel Filter
open scoped Topology

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

 theorem smallLocalField : Small.{0} K :=
  nonarchimedeanLocalField_small K

/-- The canonical valuation pulled back to the small carrier. -/
noncomputable def shrinkLocalFieldValuation :
    letI : Small.{0} K := smallLocalField K
    Valuation (Shrink.{0} K) (ValueGroupWithZero K) := by
  letI : Small.{0} K := smallLocalField K
  exact (valuation K).comap (Shrink.ringEquiv K).toRingHom

/-- The valuative relation on the small carrier, transported from `K`. -/
@[instance_reducible]
noncomputable def shrinkLocalFieldValuativeRel :
    letI : Small.{0} K := smallLocalField K
    ValuativeRel (Shrink.{0} K) := by
  letI : Small.{0} K := smallLocalField K
  exact ValuativeRel.ofValuation (shrinkLocalFieldValuation K)

/-- The small carrier inherits local compactness from `K`. -/
theorem shrinkLocalField_locallyCompact :
    letI : Small.{0} K := smallLocalField K
    LocallyCompactSpace (Shrink.{0} K) := by
  let : Small.{0} K := smallLocalField K
  exact (Shrink.homeomorph K).symm.isOpenEmbedding.locallyCompactSpace

/-- The pulled-back valuative relation is nontrivial. -/
theorem shrinkLocalField_isNontrivial :
    letI : Small.{0} K := smallLocalField K
    letI : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
    ValuativeRel.IsNontrivial (Shrink.{0} K) := by
  let : Small.{0} K := smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
  let v := shrinkLocalFieldValuation K
  let : v.Compatible := Valuation.Compatible.ofValuation v
  have hvK : (valuation K).IsNontrivial :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (valuation K)).mp inferInstance
  have hvS : v.IsNontrivial := by
    obtain ⟨x, hx0, hx1⟩ := hvK.exists_val_nontrivial
    refine ⟨(Shrink.ringEquiv K).symm x, ?_, ?_⟩
    · simpa [v, shrinkLocalFieldValuation] using hx0
    · simpa [v, shrinkLocalFieldValuation] using hx1
  exact (ValuativeRel.isNontrivial_iff_isNontrivial v).2 hvS

/-- Strict valuation comparisons are preserved by the small-carrier ring
equivalence. -/
theorem shrinkLocalField_valuation_lt_iff :
    letI : Small.{0} K := smallLocalField K
    letI : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
    ∀ x y : Shrink.{0} K,
      valuation (Shrink.{0} K) x < valuation (Shrink.{0} K) y ↔
        valuation K (Shrink.ringEquiv K x) <
          valuation K (Shrink.ringEquiv K y) := by
  let : Small.{0} K := smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
  intro x y
  let v := shrinkLocalFieldValuation K
  let : v.Compatible := Valuation.Compatible.ofValuation v
  calc
    valuation (Shrink.{0} K) x < valuation (Shrink.{0} K) y
        ↔ x <ᵥ y := (valuation (Shrink.{0} K)).vlt_iff_lt.symm
    _ ↔ v x < v y := v.vlt_iff_lt
    _ ↔ valuation K (Shrink.ringEquiv K x) <
        valuation K (Shrink.ringEquiv K y) := by
          simp [v, shrinkLocalFieldValuation]

/-- The transported topology is compatible with the transported additive
group structure. -/
theorem shrinkLocalField_isTopologicalAddGroup :
    letI : Small.{0} K := smallLocalField K
    IsTopologicalAddGroup (Shrink.{0} K) := by
  let : Small.{0} K := smallLocalField K
  change @IsTopologicalAddGroup (Shrink.{0} K)
    (TopologicalSpace.induced (Shrink.ringEquiv K) inferInstance) _
  exact isTopologicalAddGroup_induced (Shrink.ringEquiv K).toAddMonoidHom

/-- The transported topology is the valuative topology of the pulled-back
valuation. -/
theorem shrinkLocalField_isValuativeTopology :
    letI : Small.{0} K := smallLocalField K
    letI : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
    IsValuativeTopology (Shrink.{0} K) := by
  let : Small.{0} K := smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
  let : IsTopologicalAddGroup (Shrink.{0} K) :=
    shrinkLocalField_isTopologicalAddGroup K
  let e : Shrink.{0} K ≃+* K := Shrink.ringEquiv K
  let h : Shrink.{0} K ≃ₜ K := (Shrink.homeomorph K).symm
  have hnhds (s : Set (Shrink.{0} K)) :
      s ∈ 𝓝 (0 : Shrink.{0} K) ↔ h '' s ∈ 𝓝 (0 : K) := by
    have h0 : h (0 : Shrink.{0} K) = (0 : K) := by
      change e (0 : Shrink.{0} K) = 0
      exact map_zero e
    calc
      s ∈ 𝓝 (0 : Shrink.{0} K) ↔
          h ⁻¹' (h '' s) ∈ 𝓝 (0 : Shrink.{0} K) := by
            rw [Set.preimage_image_eq _ h.injective]
      _ ↔ h '' s ∈ map h (𝓝 (0 : Shrink.{0} K)) := Iff.rfl
      _ ↔ h '' s ∈ 𝓝 (0 : K) := by rw [h.map_nhds_eq, h0]
  have basisK (t : Set K) :
      t ∈ 𝓝 (0 : K) ↔
        ∃ a : K, a ≠ 0 ∧ {z : K | valuation K z < valuation K a} ⊆ t := by
    rw [IsValuativeTopology.mem_nhds_zero_iff]
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (γ : ValueGroupWithZero K)
      refine ⟨a, ?_, ?_⟩
      · intro ha0
        have hγ0 : (γ : ValueGroupWithZero K) = 0 := by
          simpa [ha0] using ha.symm
        exact γ.ne_zero hγ0
      · simpa [ha] using hγ
    · rintro ⟨a, ha0, hsub⟩
      refine ⟨Units.mk0 (valuation K a) (by simpa using ha0), ?_⟩
      simpa using hsub
  have basisSmall (s : Set (Shrink.{0} K)) :
      (∃ γ : (ValueGroupWithZero (Shrink.{0} K))ˣ,
        {z : Shrink.{0} K | valuation (Shrink.{0} K) z < γ} ⊆ s) ↔
      ∃ a : Shrink.{0} K, a ≠ 0 ∧
        {z : Shrink.{0} K |
          valuation (Shrink.{0} K) z < valuation (Shrink.{0} K) a} ⊆ s := by
    constructor
    · rintro ⟨γ, hγ⟩
      obtain ⟨a, ha⟩ :=
        ValuativeRel.valuation_surjective (γ : ValueGroupWithZero (Shrink.{0} K))
      refine ⟨a, ?_, ?_⟩
      · intro ha0
        have hγ0 : (γ : ValueGroupWithZero (Shrink.{0} K)) = 0 := by
          simpa [ha0] using ha.symm
        exact γ.ne_zero hγ0
      · simpa [ha] using hγ
    · rintro ⟨a, ha0, hsub⟩
      refine ⟨Units.mk0 (valuation (Shrink.{0} K) a) (by simpa using ha0), ?_⟩
      simpa using hsub
  apply IsValuativeTopology.of_zero
  intro s
  rw [hnhds s, basisK, basisSmall]
  constructor
  · rintro ⟨a, ha0, hsub⟩
    refine ⟨e.symm a, by simpa using ha0, ?_⟩
    intro z hz
    have hzK : e z ∈ h '' s := by
      apply hsub
      change valuation K (e z) < valuation K a
      have hv := (shrinkLocalField_valuation_lt_iff K z (e.symm a)).mp hz
      change valuation K (e z) < valuation K (e (e.symm a)) at hv
      simpa only [e.apply_symm_apply] using hv
    change e z ∈ e '' s at hzK
    rcases hzK with ⟨w, hw, hew⟩
    simpa [e.injective hew] using hw
  · rintro ⟨a, ha0, hsub⟩
    refine ⟨e a, by simpa using ha0, ?_⟩
    intro z hz
    have hzS : e.symm z ∈ s := hsub (by
      apply (shrinkLocalField_valuation_lt_iff K (e.symm z) a).2
      change valuation K (e (e.symm z)) < valuation K (e a)
      change valuation K z < valuation K (e a) at hz
      simpa only [e.apply_symm_apply] using hz)
    change z ∈ e '' s
    exact ⟨e.symm z, hzS, e.apply_symm_apply z⟩

/-- The small representative of a nonarchimedean local field is itself a
nonarchimedean local field for the transported structures. -/
theorem shrinkLocalField_isNonarchimedeanLocalField :
    letI : Small.{0} K := smallLocalField K
    letI : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
    IsNonarchimedeanLocalField (Shrink.{0} K) := by
  let : Small.{0} K := smallLocalField K
  let : ValuativeRel (Shrink.{0} K) := shrinkLocalFieldValuativeRel K
  exact {
    toIsValuativeTopology := shrinkLocalField_isValuativeTopology K
    toLocallyCompactSpace := shrinkLocalField_locallyCompact K
    toIsNontrivial := shrinkLocalField_isNontrivial K
  }

section ValuationExtension

universe v w x y

/-- A valuation-extension relation survives transport along compatible field
equivalences.  This applies in particular to the two `Shrink` equivalences. -/
theorem hasExtension_comap_ringEquivs
    {F : Type v} {G : Type w} {F₀ : Type x} {G₀ : Type y}
    [Field F] [Field G] [Field F₀] [Field G₀]
    [Algebra F G] [Algebra F₀ G₀]
    {ΓF ΓG : Type*}
    [LinearOrderedCommGroupWithZero ΓF]
    [LinearOrderedCommGroupWithZero ΓG]
    (eF : F₀ ≃+* F) (eG : G₀ ≃+* G)
    (h : ∀ a : F₀, eG (algebraMap F₀ G₀ a) =
      algebraMap F G (eF a))
    (vF : Valuation F ΓF) (vG : Valuation G ΓG)
    [vF.HasExtension vG] :
    (vF.comap eF.toRingHom).HasExtension
      (vG.comap eG.toRingHom) := by
  constructor
  rw [Valuation.isEquiv_iff_val_le_one]
  intro a
  change vF (eF a) ≤ 1 ↔ vG (eG (algebraMap F₀ G₀ a)) ≤ 1
  rw [h]
  exact (Valuation.HasExtension.val_map_le_one_iff vF vG (eF a)).symm

/-- Equivalent valuations may replace both valuations in an extension
relation.  This is useful when a transported valuation is equivalent, but
not definitionally equal, to the canonical valuation on `Shrink`. -/
theorem hasExtension_of_isEquiv
    {F : Type v} {G : Type w}
    [CommRing F] [Ring G] [Algebra F G]
    {ΓF ΓF' ΓG ΓG' : Type*}
    [LinearOrderedCommMonoidWithZero ΓF]
    [LinearOrderedCommMonoidWithZero ΓF']
    [LinearOrderedCommMonoidWithZero ΓG]
    [LinearOrderedCommMonoidWithZero ΓG']
    (vF : Valuation F ΓF) (vF' : Valuation F ΓF')
    (vG : Valuation G ΓG) (vG' : Valuation G ΓG')
    [vF.HasExtension vG]
    (hF : vF.IsEquiv vF') (hG : vG.IsEquiv vG') :
    vF'.HasExtension vG' := by
  constructor
  intro x y
  have hext : vF.IsEquiv (vG.comap (algebraMap F G)) :=
    Valuation.HasExtension.val_isEquiv_comap
  exact (hF.symm x y).trans
    ((hext x y).trans
      (hG (algebraMap F G x) (algebraMap F G y)))

end ValuationExtension

end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.DeepPrincipalUnits
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Deep principal units in mixed characteristic

This module equips the canonical `Z_p` lattice with the normalized valuation
topology and transports integral-basis coordinates through the deep
exponential--logarithm equivalence.
-/

noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

open scoped WithZero nonZeroDivisors
open Module

variable {K : Type u} [Field K]

/-! ### The canonical normalized-valuation model -/

/-- The canonical mixed-characteristic algebra and topology attached to a
normalized `ℤᵐ⁰`-valued local field.  The bundle retains both the integral
algebra context and the direct valued-field structure; installing it exposes
the coherent `Q_p`/`Z_p` scalar towers and valuation topology. -/
class MixedWithZeroValuationContext
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] where
  /-- The integral-algebra context for the local-field model obtained by
  restricting the normalized valuation to its nonzero value group. -/
  integralAlgebra :
    MixedIntegralAlgebraContext (ofWithZeroValuation v)
  /-- The valued-field structure on `K` whose valuation is the original
  normalized `WithZero (Multiplicative ℤ)`-valued valuation. -/
  valued : Valued K (WithZero (Multiplicative ℤ))

/-- The canonical normalized-valuation context. -/
@[implicit_reducible]
def mixedWithZeroValuationContext
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    MixedWithZeroValuationContext v :=
  { integralAlgebra :=
      mixedIntegralAlgebraContext (ofWithZeroValuation v)
    valued := Valued.mk' v }

/--
The valued field carries the integral algebra context `MixedIntegralAlgebraContext
(ofWithZeroValuation v)`.
-/
instance mixedWithZeroValuationContextIntegralAlgebra
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)]
    [ctx : MixedWithZeroValuationContext v] :
    MixedIntegralAlgebraContext (ofWithZeroValuation v) :=
  ctx.integralAlgebra

/-! ### Continuity for the normalized valuation used by the deep exponential–logarithm equivalence -/

/-- For a normalized `ℤᵐ⁰`-valued local field, the canonical embedding
`Q_p → K` is continuous for the direct topology induced by `v`. -/
theorem continuous_qpadicNumbersAlgebra_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous (algebraMap ℚ_[F.residueCharacteristic] K) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let p : ℕ := F.residueCharacteristic
  let direct : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let restricted : Valued K F.mrangeValueGroup :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued F.toCompleteDVF
  have hrestricted :
      @Continuous ℚ_[p] K inferInstance restricted.toTopologicalSpace
        (algebraMap ℚ_[p] K) := by
    let : Valued K F.mrangeValueGroup := restricted
    let : NontriviallyNormedField K :=
      _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F.toCompleteDVF
    change Continuous
      (fun x : ℚ_[p] =>
        ((F.qpadicNumbersEquivQpadicClosureSubfield x :
          F.qpadicClosureSubfield) : K))
    exact continuous_subtype_val.comp
      F.qpadicNumbersToQpadicClosureSubfield_isUniformInducing.uniformContinuous.continuous
  have huniform :
      (Valued.mk' v).toUniformSpace =
        (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
          F.toCompleteDVF).toUniformSpace := by
    change (Valued.mk' v).toUniformSpace =
      (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
        (WithZeroValuationTopology.completeDVF v)).toUniformSpace
    exact WithZeroValuationTopology.valuedMk_uniformSpace_eq_mrangeRestrict v
  let : Valued K (WithZero (Multiplicative ℤ)) := direct
  rw [show direct.toTopologicalSpace = restricted.toTopologicalSpace by
    exact congrArg (fun U : UniformSpace K => U.toTopologicalSpace) huniform]
  exact hrestricted

/-- The restricted map `Z_p → O_K` is continuous in the direct valuation
topology. -/
theorem continuous_padicIntToValuationSubring_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Continuous F.padicIntToValuationSubring := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  apply Continuous.subtype_mk
  exact (continuous_qpadicNumbersAlgebra_ofWithZeroValuation v).comp
    continuous_subtype_val

/-- The natural scalar multiplication of `Z_p` on `O_K` is continuous. -/
theorem continuousSMul_padicInt_valuationSubring_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  change Continuous
    (fun z : ℤ_[F.residueCharacteristic] ×
        F.toCompleteDVF.valuationSubring =>
      ((F.padicIntToValuationSubring z.1 :
        F.toCompleteDVF.valuationSubring) : K) * (z.2 : K))
  exact
    (continuous_subtype_val.comp
      ((continuous_padicIntToValuationSubring_ofWithZeroValuation v).comp
        continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)

/-- The induced action on every maximal-ideal power is continuous. -/
theorem continuousSMul_padicInt_maximalIdealPow_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (n : ℕ) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : ContinuousSMul ℤ_[F.residueCharacteristic]
      F.toCompleteDVF.valuationSubring :=
    continuousSMul_padicInt_valuationSubring_ofWithZeroValuation v
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  change Continuous
    (fun z : ℤ_[F.residueCharacteristic] ×
        ((F.toCompleteDVF.maximalIdeal ^ n :
          Ideal F.toCompleteDVF.valuationSubring)) =>
      z.1 • (z.2 : F.toCompleteDVF.valuationSubring))
  exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)

/-- The canonical p-adic action on `U^1` is jointly continuous for the
direct normalized valuation topology. -/
theorem continuousSMul_padicInt_firstPrincipalUnit_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    CompleteDVF.higherPrincipalUnitGroup.principalUnitPadicContinuousSMulOfWithZeroValuation
      v

/-- Every stable higher principal-unit subgroup inherits the joint
continuous p-adic action from `U^1`. -/
theorem continuousSMul_padicInt_higherPrincipalUnit_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    {r : ℕ} (hr : 1 ≤ r) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
      F.higherPrincipalUnitPadicModule hr
    ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) r)) :=
    F.higherPrincipalUnitPadicModule hr
  let : ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) 1)) :=
    continuousSMul_padicInt_firstPrincipalUnit_ofWithZeroValuation v
  have hinc : Continuous (F.higherPrincipalUnitAddToFirst hr) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val
  have hsmulFirst : Continuous
      (fun z : ℤ_[F.residueCharacteristic] ×
          Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
            F.toCompleteDVF r) =>
        z.1 • F.higherPrincipalUnitAddToFirst hr z.2) :=
    continuous_fst.smul (hinc.comp continuous_snd)
  refine ⟨?_⟩
  apply Continuous.subtype_mk
  apply (continuous_subtype_val.comp hsmulFirst).congr
  intro z
  exact congrArg
    (fun y :
        Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF 1) =>
      ((Additive.toMul y :
        LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup
          F.toCompleteDVF 1) : F.toCompleteDVF.valuationSubringˣ))
    (F.higherPrincipalUnitAddToFirst_smul hr z.1 z.2).symm

/-- The integral-basis coordinates on a maximal-ideal power are a
homeomorphism for the direct normalized valuation topology. -/
noncomputable def mixed_maximalIdealPowHomeomorphPi_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (n : ℕ) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) ≃ₜ
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let p : ℕ := F.residueCharacteristic
  let d : ℕ := Module.finrank ℚ_[p] K
  letI : Module.Finite ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFinite n
  letI : Module.Free ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFree n
  letI : ContinuousSMul ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    continuousSMul_padicInt_maximalIdealPow_ofWithZeroValuation v n
  letI : ContinuousAdd
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
    refine ⟨?_⟩
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst)).add
      (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
  let b : Basis (Fin d) ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    Module.finBasisOfFinrankEq ℤ_[p]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring))
      (by simpa [d] using
        F.mixed_maximalIdealPow_finrank n)
  let e := b.equivFun
  have heinv : Continuous e.symm := by
    have hsum : Continuous (fun x : Fin d → ℤ_[p] => ∑ i, x i • b i) := by
      fun_prop
    convert hsum using 1
    funext x
    exact b.equivFun_symm_apply x
  exact
    (e.symm.toEquiv.toHomeomorphOfContinuousClosed
      heinv heinv.isClosedMap).symm

/-! ### the deep exponential–logarithm equivalence connected to the integral basis -/

/-- The logarithmic depth inequality forces a positive filtration level. -/
theorem mixed_one_le_of_log_level
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    1 ≤ n := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpden : (0 : ℚ) < (F.residueCharacteristic : ℚ) - 1 := by
    have hpq : (1 : ℚ) < F.residueCharacteristic := by
      exact_mod_cast F.residueCharacteristic_prime.one_lt
    linarith
  have hepos : (0 : ℚ) <
      (ramificationIndexOfWithZeroValuation v : ℚ) := by
    exact_mod_cast ramificationIndexOfWithZeroValuation_pos v
  have hnq : (0 : ℚ) < (n : ℚ) :=
    lt_trans (div_pos hepos hpden) hlevel
  exact_mod_cast hnq

/-- The logarithm direction of the deep exponential–logarithm equivalence, written as a topological
additive equivalence `U^n ≃ₜ+ m^n`. -/
noncomputable def mixed_deepLogContinuousAddEquiv
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₜ+
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact continuousAddEquivOfMultiplicativeSource
    (MultiplicativeIntegerValuation.chosenExpLogContinuousMulEquiv
      v hv n hlevel)

/-- The deep logarithm is compatible with natural scalars (ordinary powers)
before the density argument upgrades it to all of `Z_p`. -/
theorem mixed_deepLog_map_natCast_smul
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ))
    (m : ℕ)
    (x : Additive
      (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup ((ofWithZeroValuation v).toCompleteDVF) n)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    mixed_deepLogContinuousAddEquiv
        v hv n hlevel
        ((m : ℤ_[F.residueCharacteristic]) • x) =
      (m : ℤ_[F.residueCharacteristic]) •
        mixed_deepLogContinuousAddEquiv
          v hv n hlevel x := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  change
    (mixed_deepLogContinuousAddEquiv v hv n hlevel).toAddEquiv.toAddMonoidHom
        (m • x) =
      m •
        (mixed_deepLogContinuousAddEquiv v hv n hlevel).toAddEquiv.toAddMonoidHom x
  exact
    (mixed_deepLogContinuousAddEquiv v hv n hlevel).toAddEquiv.toAddMonoidHom.map_nsmul
      m x

/-- At a depth allowed by the deep exponential–logarithm equivalence, logarithm is a `Z_p`-linear
equivalence from `U^n` to the additive ideal `m^n`. -/
noncomputable def mixed_deepLogLinearEquiv
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₗ[
        ℤ_[F.residueCharacteristic]]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  letI : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  letI : ContinuousSMul ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    continuousSMul_padicInt_higherPrincipalUnit_ofWithZeroValuation v hn
  letI : ContinuousSMul ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    continuousSMul_padicInt_maximalIdealPow_ofWithZeroValuation v n
  let e := mixed_deepLogContinuousAddEquiv
    v hv n hlevel
  exact padicLinearEquivOfContinuousAddEquiv e.toAddEquiv e.continuous

/-- The deep principal-unit group is finite over `Z_p`; via logarithm it is
finite free of the same rank as `O_K`. -/
theorem mixed_deepPrincipalUnit_moduleFinite
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    Module.Finite ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  let : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  let : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  let : Module.Finite ℤ_[F.residueCharacteristic]
      ((F.toCompleteDVF.maximalIdeal ^ n :
        Ideal F.toCompleteDVF.valuationSubring)) :=
    F.mixed_maximalIdealPow_moduleFinite n
  exact Module.Finite.equiv
    (mixed_deepLogLinearEquiv
      v hv n hlevel).symm

/-- Integral-basis coordinates after logarithm give the algebraic coordinate isomorphism `U^n ≃ Z_p^d`. -/
noncomputable def mixed_deepPrincipalUnitLinearEquivPi
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    letI : Module ℤ_[F.residueCharacteristic]
        (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
      F.higherPrincipalUnitPadicModule hn
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₗ[
        ℤ_[F.residueCharacteristic]]
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let hn : 1 ≤ n := mixed_one_le_of_log_level v n hlevel
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  letI : Module ℤ_[F.residueCharacteristic]
      (Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n)) :=
    F.higherPrincipalUnitPadicModule hn
  exact
    (mixed_deepLogLinearEquiv
      v hv n hlevel).trans
        (F.mixed_maximalIdealPowLinearEquivPi n)

/-- The same coordinate identification is a homeomorphism, as asserted
explicitly in the mixed-characteristic field-unit structure theorem. -/
noncomputable def mixed_deepPrincipalUnitHomeomorphPi
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (hv : Function.Surjective v)
    (n : ℕ)
    (hlevel :
      (ramificationIndexOfWithZeroValuation v : ℚ) /
          (((ofWithZeroValuation v).residueCharacteristic : ℚ) - 1) <
        (n : ℚ)) :
    let F : LocalField.{u, 0} K := ofWithZeroValuation v
    letI : MixedWithZeroValuationContext v :=
      mixedWithZeroValuationContext v
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    Additive (LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup (F.toCompleteDVF) n) ≃ₜ
      (Fin (Module.finrank ℚ_[F.residueCharacteristic] K) →
        ℤ_[F.residueCharacteristic]) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  letI : MixedWithZeroValuationContext v :=
    mixedWithZeroValuationContext v
  letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  exact
    (mixed_deepLogContinuousAddEquiv
      v hv n hlevel).toHomeomorph.trans
        (mixed_maximalIdealPowHomeomorphPi_ofWithZeroValuation
          v n)

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

end
