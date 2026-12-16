-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Algebra.GroupWithZero.Torsion
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.NormalClosure
public import DZ436.P0069
public import DZ436.P0036
public import DZ436.P0034
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Finite.Extension
public import DZ436.P0013
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import DZ436.P0071
public import DZ436.P0055
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Basic.Denumerable
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Finset.Max
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.SeparableNormValuation
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

namespace LocalClassFieldTheory

open LocalFieldTheory

/-!
# Finite local reciprocity: normalized valuation of field norms

This file supplies the local-field calculation used when the abstract
class-formation framework is specialized to separable-closure units.  All
ramification and residue degrees below are the actual invariants of the
valuation-ring extension; no packaged norm-valuation hypothesis is assumed.
-/

noncomputable section

universe u v w

open scoped BigOperators ValuativeRel
open IsNonarchimedeanLocalField

section SeparableIdealNorm

variable (R : Type u) (S : Type v)
  [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [IsIntegrallyClosed R] [IsIntegrallyClosed S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

local instance : Algebra (FractionRing R) (FractionRing S) :=
  FractionRing.liftAlgebra R (FractionRing S)

/-- A normal closure inside a separable ambient field is separable over the
base whenever the extension being closed is separable.  Keeping this
field-theoretic step separate prevents the integral-closure transport below
from repeatedly elaborating the full `iSup` of embedding ranges. -/
private theorem intermediateNormalClosure_isSeparable_of_isSeparable
    (K : Type u) (L : Type v) (A : Type w)
    [Field K] [Field L] [Field A]
    [Algebra K L] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] [Algebra.IsSeparable K L] :
    Algebra.IsSeparable K (IntermediateField.normalClosure K L A) := by
  change Algebra.IsSeparable K ↥(⨆ f : L →ₐ[K] A, f.fieldRange)
  exact IntermediateField.isSeparable_iSup K A
    (h := fun f => AlgEquiv.Algebra.isSeparable (AlgEquiv.ofInjectiveField f))

/-- The field-theoretic normal closure of a finite separable extension is
Galois, with no perfectness assumption on the base. -/
private theorem intermediateNormalClosure_isGalois_of_isSeparable
    (K : Type u) (L : Type v) (A : Type w)
    [Field K] [Field L] [Field A]
    [Algebra K L] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Normal K A] :
    IsGalois K (IntermediateField.normalClosure K L A) := by
  exact
    { to_isSeparable :=
        intermediateNormalClosure_isSeparable_of_isSeparable K L A
      to_normal := normalClosure.normal K L A }

/-- A finite extension remains finite over the field-theoretic normal
closure when viewed from the top of the tower. -/
private theorem intermediateNormalClosure_finiteDimensional_top
    (K : Type u) (L : Type v) (A : Type w)
    [Field K] [Field L] [Field A]
    [Algebra K L] [Algebra K A] [Algebra L A]
    [IsScalarTower K L A] [FiniteDimensional K L] :
    let E := IntermediateField.normalClosure K L A
    letI : Algebra L E := normalClosure.algebra K L A
    FiniteDimensional L E := by
  exact Module.Finite.right K L (IntermediateField.normalClosure K L A)

omit [IsIntegrallyClosed R] [IsIntegrallyClosed S] in
/-- The integral normal closure has the field-theoretic normal closure as
its fraction field. -/
private theorem ringNormalClosure_isFractionRing :
    let K := FractionRing R
    let L := FractionRing S
    let A := AlgebraicClosure L
    let E := IntermediateField.normalClosure K L A
    let T := Ring.NormalClosure R S
    letI : Algebra L E := normalClosure.algebra K L A
    letI : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra
    letI : Algebra T E := by
      change Algebra (integralClosure S E) E
      infer_instance
    IsFractionRing T E := by
  let K := FractionRing R
  let L := FractionRing S
  let A := AlgebraicClosure L
  let E := IntermediateField.normalClosure K L A
  let : Algebra L E := normalClosure.algebra K L A
  let T := Ring.NormalClosure R S
  let : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra
  let : IsScalarTower S L E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Algebra T E := by
    change Algebra (integralClosure S E) E
    infer_instance
  let : FiniteDimensional L E :=
    intermediateNormalClosure_finiteDimensional_top K L A
  change IsFractionRing (integralClosure S E) E
  exact integralClosure.isFractionRing_of_finite_extension L E

omit [IsIntegrallyClosed R] [IsIntegrallyClosed S] in
/-- Transport Galoisness from the field-theoretic normal closure to the
fraction field of the integral normal closure. -/
private theorem ringNormalClosure_isGalois_transport :
    let K := FractionRing R
    let L := FractionRing S
    let A := AlgebraicClosure L
    let E := IntermediateField.normalClosure K L A
    let T := Ring.NormalClosure R S
    letI : Algebra K E := SubalgebraClass.toAlgebra E
    letI : Algebra K (FractionRing T) :=
      FractionRing.liftAlgebra R (FractionRing T)
    IsGalois K E → IsGalois K (FractionRing T) := by
  simp only
  let K := FractionRing R
  let L := FractionRing S
  let A := AlgebraicClosure L
  let E := IntermediateField.normalClosure K L A
  let : Algebra L E := normalClosure.algebra K L A
  let T := Ring.NormalClosure R S
  let : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra
  let : IsScalarTower S L E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Algebra T E := by
    change Algebra (integralClosure S E) E
    infer_instance
  let : IsScalarTower S T E :=
    IsScalarTower.subalgebra' S E E (integralClosure S E)
  let : IsScalarTower R L E := IsScalarTower.to₁₃₄ R K L E
  let : IsScalarTower R S E := IsScalarTower.to₁₂₄ R S L E
  let : IsScalarTower R T E := IsScalarTower.to₁₃₄ R S T E
  let : IsFractionRing T E := ringNormalClosure_isFractionRing R S
  intro hGalois
  refine IsGalois.of_equiv_equiv (F := K) («E» := E)
    (f := (FractionRing.algEquiv R K).symm.toRingEquiv)
    (g := (FractionRing.algEquiv T E).symm.toRingEquiv) ?_
  ext
  simpa using IsFractionRing.algEquiv_commutes
    (FractionRing.algEquiv R K).symm
    (FractionRing.algEquiv T E).symm _

omit [IsIntegrallyClosed R] in
/-- Finiteness of the integral normal closure follows from separability of
the original fraction-field extension. -/
private theorem ringNormalClosure_moduleFinite_of_isSeparable
    [IsNoetherianRing S]
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)] :
    Module.Finite S (Ring.NormalClosure R S) := by
  let K := FractionRing R
  let L := FractionRing S
  let A := AlgebraicClosure L
  let E := IntermediateField.normalClosure K L A
  let : Algebra L E := normalClosure.algebra K L A
  let T := Ring.NormalClosure R S
  let : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra
  let : IsScalarTower S L E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Algebra T E := by
    change Algebra (integralClosure S E) E
    infer_instance
  let : IsScalarTower S T E :=
    IsScalarTower.subalgebra' S E E (integralClosure S E)
  let : IsIntegralClosure T S E := integralClosure.isIntegralClosure S E
  let : FiniteDimensional L E :=
    intermediateNormalClosure_finiteDimensional_top K L A
  let : Algebra.IsSeparable K E :=
    intermediateNormalClosure_isSeparable_of_isSeparable K L A
  let : Algebra.IsSeparable L E :=
    Algebra.isSeparable_tower_top_of_isSeparable K L E
  change Module.Finite S (integralClosure S E)
  exact IsIntegralClosure.finite S L E (integralClosure S E)

end SeparableIdealNorm

section SeparableIdealNormDedekind

variable (R : Type u) (S : Type v)
  [CommRing R] [IsDomain R] [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

local instance : Algebra (FractionRing R) (FractionRing S) :=
  FractionRing.liftAlgebra R (FractionRing S)

/-- The same separable normal-closure construction is Dedekind when the
original rings are Dedekind. -/
private theorem ringNormalClosure_isDedekindDomain_of_isSeparable
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)] :
    IsDedekindDomain (Ring.NormalClosure R S) := by
  let K := FractionRing R
  let L := FractionRing S
  let A := AlgebraicClosure L
  let E := IntermediateField.normalClosure K L A
  let : Algebra L E := normalClosure.algebra K L A
  let T := Ring.NormalClosure R S
  let : Algebra S E := ((algebraMap L E).comp (algebraMap S L)).toAlgebra
  let : IsScalarTower S L E := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rfl
  let : Algebra T E := by
    change Algebra (integralClosure S E) E
    infer_instance
  let : IsScalarTower S T E :=
    IsScalarTower.subalgebra' S E E (integralClosure S E)
  let : IsIntegralClosure T S E := integralClosure.isIntegralClosure S E
  let : FiniteDimensional L E :=
    intermediateNormalClosure_finiteDimensional_top K L A
  let : Algebra.IsSeparable K E :=
    intermediateNormalClosure_isSeparable_of_isSeparable K L A
  let : Algebra.IsSeparable L E :=
    Algebra.isSeparable_tower_top_of_isSeparable K L E
  change IsDedekindDomain (integralClosure S E)
  exact integralClosure.isDedekindDomain S L E

end SeparableIdealNormDedekind

section SeparableIdealNormGalois

variable (R : Type u) (S : Type v)
  [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

local instance : Algebra (FractionRing R) (FractionRing S) :=
  FractionRing.liftAlgebra R (FractionRing S)

/-- The normal closure of a finite separable extension of fraction fields is
Galois without assuming that the base fraction field is perfect.  Mathlib's
default instance uses perfectness because it treats arbitrary finite
extensions; here separability is precisely the available hypothesis. -/
theorem ringNormalClosure_isGalois_of_isSeparable
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)] :
    IsGalois (FractionRing R)
      (FractionRing (Ring.NormalClosure R S)) := by
  let K := FractionRing R
  let L := FractionRing S
  let A := AlgebraicClosure L
  let E := IntermediateField.normalClosure K L A
  let T := Ring.NormalClosure R S
  exact ringNormalClosure_isGalois_transport R S
    (intermediateNormalClosure_isGalois_of_isSeparable K L A)

end SeparableIdealNormGalois

section SeparableIdealNormRelNorm

variable (R : Type u) (S : Type v)
  [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

attribute [local instance] FractionRing.liftAlgebra

/-- Relative ideal norm of a maximal ideal in a finite separable extension.
This is the separable replacement for mathlib's perfect-base theorem and is
proved by the same normal-closure descent. -/
theorem relNorm_eq_pow_inertiaDeg_of_isSeparable
    [Algebra.IsSeparable (FractionRing R) (FractionRing S)]
    (P : Ideal S) (p : Ideal R) [P.LiesOver p]
    [P.IsMaximal] [p.IsMaximal] :
    Ideal.relNorm R P = p ^ P.inertiaDeg R := by
  let T := Ring.NormalClosure R S
  let : Module.Finite S T :=
    ringNormalClosure_moduleFinite_of_isSeparable R S
  let : Module.Finite R T := Module.Finite.trans S T
  let : IsDedekindDomain T :=
    ringNormalClosure_isDedekindDomain_of_isSeparable R S
  let : IsScalarTower R (FractionRing S) (FractionRing T) :=
    IsScalarTower.to₁₃₄ R S (FractionRing S) (FractionRing T)
  let : IsScalarTower (FractionRing R) (FractionRing S) (FractionRing T) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply IsFractionRing.ringHom_ext (A := R)
      intro x
      rw [← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing T)]
      change algebraMap R (FractionRing T) x =
        algebraMap (FractionRing S) (FractionRing T)
          (algebraMap (FractionRing R) (FractionRing S)
            (algebraMap R (FractionRing R) x))
      rw [← IsScalarTower.algebraMap_apply R (FractionRing R) (FractionRing S),
        ← IsScalarTower.algebraMap_apply R (FractionRing S) (FractionRing T)])
  let : IsGalois (FractionRing R) (FractionRing T) :=
    ringNormalClosure_isGalois_of_isSeparable R S
  let : IsGalois (FractionRing S) (FractionRing T) :=
    IsGalois.tower_top_of_isGalois
      (FractionRing R) (FractionRing S) (FractionRing T)
  obtain ⟨Q, hQm, hQP⟩ : ∃ Q : Ideal T, Q.IsMaximal ∧ Q.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  let : Q.IsMaximal := hQm
  let : Q.LiesOver P := hQP
  let : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  have h := Ideal.relNorm_eq_pow_of_isPrime_isGalois Q p
  rwa [← Ideal.relNorm_relNorm R S,
    Ideal.relNorm_eq_pow_of_isPrime_isGalois Q P, map_pow,
    Ideal.inertiaDeg_tower (R := R) P Q, pow_mul, pow_left_inj] at h
  exact Nat.ne_zero_iff_zero_lt.mpr (Ideal.inertiaDeg_pos Q S)

end SeparableIdealNormRelNorm

attribute [local instance] FractionRing.liftAlgebra

/-- The image of the base maximal ideal in a finite local-field extension is
the power of the upstairs maximal ideal given by the actual Dedekind
ramification index. -/
theorem maximalIdeal_map_eq_maximalIdeal_pow_ramificationIdx
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    Ideal.map (algebraMap 𝒪[K] 𝒪[L]) (𝓂[K] : Ideal 𝒪[K]) =
      (𝓂[L] : Ideal 𝒪[L]) ^
        (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] := by
  have hp : (𝓂[K] : Ideal 𝒪[K]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField
      (IsLocalRing.maximalIdeal.isMaximal 𝒪[K])
      (IsDiscreteValuationRing.not_isField 𝒪[K])
  have hfactor := Ideal.map_algebraMap_eq_finsetProd_pow
    (R := 𝒪[L]) (S := 𝒪[K]) (p := (𝓂[K] : Ideal 𝒪[K])) hp
  have hsingleton : ((𝓂[K] : Ideal 𝒪[K]).primesOver 𝒪[L]).toFinset =
      ({(𝓂[L] : Ideal 𝒪[L])} : Finset (Ideal 𝒪[L])) := by
    ext P
    simp [IsLocalRing.primesOver_eq 𝒪[L] hp]
  rw [hsingleton] at hfactor
  simpa using hfactor

/-- Integral closure and separability produce the finite valuation-ring
module needed by the preceding ideal factorization. -/
theorem maximalIdeal_map_eq_maximalIdeal_pow_ramificationIdx_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    Ideal.map (algebraMap 𝒪[K] 𝒪[L]) (𝓂[K] : Ideal 𝒪[K]) =
      (𝓂[L] : Ideal 𝒪[L]) ^
        (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] := by
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    integerRing_moduleFinite_of_isIntegralClosure K L
  exact maximalIdeal_map_eq_maximalIdeal_pow_ramificationIdx K L

/-- Separability of an actual field extension transfers to the canonical
fraction fields of its valuation integer rings. -/
theorem fractionRing_integerRing_isSeparable
    (K : Type u) (L : Type v)
    [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L]
    [Algebra K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)] :
    Algebra.IsSeparable (FractionRing 𝒪[K]) (FractionRing 𝒪[L]) := by
  apply Algebra.IsSeparable.of_equiv_equiv
    (FractionRing.algEquiv 𝒪[K] K).symm.toRingEquiv
    (FractionRing.algEquiv 𝒪[L] L).symm.toRingEquiv
  ext x
  exact IsFractionRing.algEquiv_commutes
    (FractionRing.algEquiv 𝒪[K] K).symm
    (FractionRing.algEquiv 𝒪[L] L).symm x

/-- In a finite separable local-field extension, the relative ideal norm of
the upstairs maximal ideal is the residue-degree power of the base maximal
ideal. -/
theorem relNorm_maximalIdeal_eq_pow_residue_finrank
    (K : Type u) (L : Type v)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    Ideal.relNorm 𝒪[K] (𝓂[L] : Ideal 𝒪[L]) =
      (𝓂[K] : Ideal 𝒪[K]) ^ Module.finrank 𝓀[K] 𝓀[L] := by
  let : Algebra.IsSeparable (FractionRing 𝒪[K]) (FractionRing 𝒪[L]) :=
    fractionRing_integerRing_isSeparable K L
  have h := relNorm_eq_pow_inertiaDeg_of_isSeparable
    𝒪[K] 𝒪[L] (𝓂[L] : Ideal 𝒪[L]) (𝓂[K] : Ideal 𝒪[K])
  rw [Ideal.inertiaDeg_eq_of_isMaximal
    (𝓂[K] : Ideal 𝒪[K]) (𝓂[L] : Ideal 𝒪[L])] at h
  exact h

/-- The norm of the chosen upstairs prime element has base normalized value
the negative of the actual residue degree, for every finite separable
extension (not only a Galois one). -/
theorem v_normUnits_integerRingUniformizerFieldUnit_of_isSeparable
    (K : Type u) (L : Type v)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    v K (Additive.ofMul
        (normUnits K L (integerRingUniformizerFieldUnit L))) =
      -(Module.finrank 𝓀[K] 𝓀[L] : Int) := by
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    IsIntegralClosure.finite 𝒪[K] K L 𝒪[L]
  let f : Nat := Module.finrank 𝓀[K] 𝓀[L]
  have hspan :
      Ideal.span
          (Set.singleton (Algebra.intNorm 𝒪[K] 𝒪[L]
            (chosenIntegerRingUniformizer L))) =
        Ideal.span (Set.singleton (chosenIntegerRingUniformizer K ^ f)) := by
    calc
      Ideal.span
          (Set.singleton (Algebra.intNorm 𝒪[K] 𝒪[L]
            (chosenIntegerRingUniformizer L))) =
          Ideal.relNorm 𝒪[K]
            (Ideal.span ({chosenIntegerRingUniformizer L} : Set 𝒪[L])) := by
        exact (Ideal.spanNorm_singleton (R := 𝒪[K])
          (r := chosenIntegerRingUniformizer L)).symm
      _ = Ideal.relNorm 𝒪[K] (𝓂[L] : Ideal 𝒪[L]) := by
        rw [chosenIntegerRingUniformizer_maximalIdeal_eq L]
      _ = (𝓂[K] : Ideal 𝒪[K]) ^ f := by
        simpa [f] using relNorm_maximalIdeal_eq_pow_residue_finrank K L
      _ = Ideal.span (Set.singleton (chosenIntegerRingUniformizer K ^ f)) :=
        maximalIdeal_pow_eq_span_uniformizer_pow K f
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hfieldUnits :
      normUnits K L (integerRingUniformizerFieldUnit L) *
        integerUnitsToFieldUnits K u =
      integerRingUniformizerFieldUnit K ^ f := by
    apply Units.ext
    have huField := congrArg (algebraMap 𝒪[K] K) hu
    rw [map_mul, Algebra.algebraMap_intNorm (K := K) (L := L)] at huField
    change
      Algebra.norm K (algebraMap 𝒪[L] L (chosenIntegerRingUniformizer L)) *
          algebraMap 𝒪[K] K (u : 𝒪[K]) =
        algebraMap 𝒪[K] K (chosenIntegerRingUniformizer K) ^ f
    exact huField
  have hvalue := congrArg
    (fun z : Kˣ => v K (Additive.ofMul z)) hfieldUnits
  change v K (Additive.ofMul
      (normUnits K L (integerRingUniformizerFieldUnit L) *
        integerUnitsToFieldUnits K u)) =
    v K (Additive.ofMul (integerRingUniformizerFieldUnit K ^ f)) at hvalue
  rw [v_mul, v_integerUnitsToFieldUnits, add_zero, v_pow,
    v_integerRingUniformizerFieldUnit] at hvalue
  simpa [f] using hvalue

/-- The norm of the positive generator (the inverse chosen prime element) has
base normalized value equal to the actual residue degree. -/
theorem v_normUnits_inverseIntegerRingUniformizerFieldUnit_of_isSeparable
    (K : Type u) (L : Type v)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    v K (Additive.ofMul
        (normUnits K L (inverseIntegerRingUniformizerFieldUnit L))) =
      (Module.finrank 𝓀[K] 𝓀[L] : Int) := by
  rw [inverseIntegerRingUniformizerFieldUnit, map_inv, v_inv,
    v_normUnits_integerRingUniformizerFieldUnit_of_isSeparable]
  simp only [neg_neg]

/-- Finite local reciprocity, normalized norm calculation for every finite separable
local-field extension: the normalized value of a field norm is the actual
residue degree times the upstairs normalized value. -/
theorem v_normUnits_eq_residue_finrank_mul_of_isSeparable
    (K : Type u) (L : Type v)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (x : Lˣ) :
    v K (Additive.ofMul (normUnits K L x)) =
      (Module.finrank 𝓀[K] 𝓀[L] : Int) *
        v L (Additive.ofMul x) := by
  let ϖ : Lˣ := inverseIntegerRingUniformizerFieldUnit L
  have hϖ : v L (Additive.ofMul ϖ) = 1 :=
    v_inverseIntegerRingUniformizerFieldUnit L
  let n : Int := v L (Additive.ofMul x)
  let a : 𝒪[L]ˣ := uniformizerUnitFactor L ϖ hϖ x
  have haNorm :
      normUnits K L (integerUnitsToFieldUnits L a) =
        integerUnitsToFieldUnits K (normIntegerUnits K L a) := by
    apply Units.ext
    rfl
  have hx : integerUnitsToFieldUnits L a * ϖ ^ n = x := by
    exact uniformizerUnitFactor_mul_uniformizer_zpow L ϖ hϖ x
  have hxNorm :
      normUnits K L x =
        integerUnitsToFieldUnits K (normIntegerUnits K L a) *
          (normUnits K L ϖ) ^ n := by
    calc
      normUnits K L x =
          normUnits K L (integerUnitsToFieldUnits L a * ϖ ^ n) :=
        congrArg (normUnits K L) hx.symm
      _ = normUnits K L (integerUnitsToFieldUnits L a) *
          (normUnits K L ϖ) ^ n := by
        simp only [map_mul, map_zpow]
      _ = integerUnitsToFieldUnits K (normIntegerUnits K L a) *
          (normUnits K L ϖ) ^ n := by rw [haNorm]
  rw [hxNorm, v_mul, v_integerUnitsToFieldUnits, zero_add, v_zpow,
    v_normUnits_inverseIntegerRingUniformizerFieldUnit_of_isSeparable]
  simp only [n]
  ring

/-- The image of the chosen base prime element has upstairs normalized value
the negative of the actual ramification index. -/
theorem v_mapBaseUnitsToExtensionUnits_integerRingUniformizerFieldUnit
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]] :
    v L (Additive.ofMul
        (mapBaseUnitsToExtensionUnits K L
          (integerRingUniformizerFieldUnit K))) =
      -((𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] : Int) := by
  let e := (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K]
  have hspan :
      Ideal.span
          (Set.singleton (integerRingMapOfValuationExtension K L
            (chosenIntegerRingUniformizer K))) =
        Ideal.span (Set.singleton (chosenIntegerRingUniformizer L ^ e)) := by
    calc
      Ideal.span
          (Set.singleton (integerRingMapOfValuationExtension K L
            (chosenIntegerRingUniformizer K))) =
          Ideal.map (algebraMap 𝒪[K] 𝒪[L])
            (𝓂[K] : Ideal 𝒪[K]) := by
        rw [chosenIntegerRingUniformizer_maximalIdeal_eq K,
          Ideal.map_span, Set.image_singleton]
        rfl
      _ = (𝓂[L] : Ideal 𝒪[L]) ^ e := by
        exact maximalIdeal_map_eq_maximalIdeal_pow_ramificationIdx K L
      _ = Ideal.span (Set.singleton (chosenIntegerRingUniformizer L ^ e)) :=
        maximalIdeal_pow_eq_span_uniformizer_pow L e
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hfieldUnits :
      mapBaseUnitsToExtensionUnits K L
          (integerRingUniformizerFieldUnit K) *
        integerUnitsToFieldUnits L u =
      integerRingUniformizerFieldUnit L ^ e := by
    apply Units.ext
    have huField := congrArg (fun z : 𝒪[L] => (z : L)) hu
    simpa [integerRingMapOfValuationExtension] using huField
  have hvalue := congrArg
    (fun z : Lˣ => v L (Additive.ofMul z)) hfieldUnits
  change v L (Additive.ofMul
      (mapBaseUnitsToExtensionUnits K L
          (integerRingUniformizerFieldUnit K) *
        integerUnitsToFieldUnits L u)) =
    v L (Additive.ofMul (integerRingUniformizerFieldUnit L ^ e)) at hvalue
  rw [v_mul, v_integerUnitsToFieldUnits, add_zero, v_pow,
    v_integerRingUniformizerFieldUnit] at hvalue
  simpa [e] using hvalue

/-- Integral closure and separability produce the module-finiteness used in
the uniformizer scaling calculation. -/
theorem v_mapBaseUnitsToExtensionUnits_integerRingUniformizerFieldUnit_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    v L (Additive.ofMul
        (mapBaseUnitsToExtensionUnits K L
          (integerRingUniformizerFieldUnit K))) =
      -((𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] : Int) := by
  let : Module.Finite 𝒪[K] 𝒪[L] :=
    integerRing_moduleFinite_of_isIntegralClosure K L
  exact
    v_mapBaseUnitsToExtensionUnits_integerRingUniformizerFieldUnit K L

/-- Base extension commutes with the two canonical inclusions of valuation
integer units into field units. -/
theorem mapBaseUnitsToExtensionUnits_integerUnitsToFieldUnits
    (K L : Type u)
    [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L]
    [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    (x : 𝒪[K]ˣ) :
    mapBaseUnitsToExtensionUnits K L (integerUnitsToFieldUnits K x) =
      integerUnitsToFieldUnits L
        (Units.map (algebraMap 𝒪[K] 𝒪[L]).toMonoidHom x) := by
  apply Units.ext
  rfl

/-- The positive generator (the inverse chosen prime element) scales by the
actual ramification index under base extension. -/
theorem v_mapBaseUnitsToExtensionUnits_inverseIntegerRingUniformizerFieldUnit_of_isIntegralClosure
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    v L (Additive.ofMul
        (mapBaseUnitsToExtensionUnits K L
          (inverseIntegerRingUniformizerFieldUnit K))) =
      ((𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] : Int) := by
  rw [inverseIntegerRingUniformizerFieldUnit,
    (mapBaseUnitsToExtensionUnits K L).map_inv, v_inv,
    v_mapBaseUnitsToExtensionUnits_integerRingUniformizerFieldUnit_of_isIntegralClosure]
  simp only [neg_neg]

/-- Normalized valuations in a finite separable local-field extension scale
under the base embedding by the actual ramification index. -/
theorem v_mapBaseUnitsToExtensionUnits_eq_ramificationIdx_mul
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (x : Kˣ) :
    v L (Additive.ofMul (mapBaseUnitsToExtensionUnits K L x)) =
      ((𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K] : Int) *
        v K (Additive.ofMul x) := by
  let ϖ : Kˣ := inverseIntegerRingUniformizerFieldUnit K
  have hϖ : v K (Additive.ofMul ϖ) = 1 :=
    v_inverseIntegerRingUniformizerFieldUnit K
  let n : Int := v K (Additive.ofMul x)
  let a : 𝒪[K]ˣ := uniformizerUnitFactor K ϖ hϖ x
  let aL : 𝒪[L]ˣ := Units.map
    (algebraMap 𝒪[K] 𝒪[L]).toMonoidHom a
  have haMap :
      mapBaseUnitsToExtensionUnits K L (integerUnitsToFieldUnits K a) =
        integerUnitsToFieldUnits L aL := by
    exact mapBaseUnitsToExtensionUnits_integerUnitsToFieldUnits K L a
  have hx : integerUnitsToFieldUnits K a * ϖ ^ n = x := by
    exact uniformizerUnitFactor_mul_uniformizer_zpow K ϖ hϖ x
  have hxMap :
      mapBaseUnitsToExtensionUnits K L x =
        integerUnitsToFieldUnits L aL *
          (mapBaseUnitsToExtensionUnits K L ϖ) ^ n := by
    calc
      mapBaseUnitsToExtensionUnits K L x =
          mapBaseUnitsToExtensionUnits K L
            (integerUnitsToFieldUnits K a * ϖ ^ n) :=
        congrArg (mapBaseUnitsToExtensionUnits K L) hx.symm
      _ = mapBaseUnitsToExtensionUnits K L
            (integerUnitsToFieldUnits K a) *
          (mapBaseUnitsToExtensionUnits K L ϖ) ^ n := by
        simp only [map_mul, map_zpow]
      _ = integerUnitsToFieldUnits L aL *
          (mapBaseUnitsToExtensionUnits K L ϖ) ^ n := by rw [haMap]
  rw [hxMap, v_mul, v_integerUnitsToFieldUnits, zero_add, v_zpow,
    v_mapBaseUnitsToExtensionUnits_inverseIntegerRingUniformizerFieldUnit_of_isIntegralClosure]
  simp only [n]
  ring

/-- The Galois specialization of the finite-separable normalized norm
calculation in the finite local reciprocity construction. -/
theorem v_normUnits_eq_residue_finrank_mul_of_isGalois
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L]
    (x : Lˣ) :
    v K (Additive.ofMul (normUnits K L x)) =
      (Module.finrank 𝓀[K] 𝓀[L] : Int) *
        v L (Additive.ofMul x) :=
  v_normUnits_eq_residue_finrank_mul_of_isSeparable K L x

/-- Finite local reciprocity, normalized norm range for every finite separable
local-field extension.  Surjectivity of the upstairs normalized valuation
turns the pointwise norm formula into the exact subgroup `fℤ`. -/
theorem valuationMap_comp_normUnits_range_eq_zmultiples_of_isSeparable
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    ((valuationMap K).comp
      (MonoidHom.toAdditive (normUnits K L))).range =
        AddSubgroup.zmultiples (Module.finrank 𝓀[K] 𝓀[L] : Int) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨valuationMap L x, ?_⟩
    change valuationMap L x • (Module.finrank 𝓀[K] 𝓀[L] : Int) =
      valuationMap K
        (Additive.ofMul (normUnits K L (Additive.toMul x)))
    have hnorm :=
      v_normUnits_eq_residue_finrank_mul_of_isSeparable K L (Additive.toMul x)
    simpa [valuationMap_apply, zsmul_eq_mul, mul_comm] using hnorm.symm
  · intro hz
    rw [AddSubgroup.mem_zmultiples_iff] at hz
    obtain ⟨m, hm⟩ := hz
    obtain ⟨x, hx⟩ := valuationMap_surjective L m
    refine ⟨x, ?_⟩
    change valuationMap K
      (Additive.ofMul (normUnits K L (Additive.toMul x))) = z
    have hnorm :=
      v_normUnits_eq_residue_finrank_mul_of_isSeparable K L (Additive.toMul x)
    calc
      valuationMap K
          (Additive.ofMul (normUnits K L (Additive.toMul x))) =
          (Module.finrank 𝓀[K] 𝓀[L] : Int) * valuationMap L x := by
        simpa [valuationMap_apply] using hnorm
      _ = z := by
        rw [hx]
        simpa [zsmul_eq_mul, mul_comm] using hm

/-- The Galois specialization of the finite-separable norm-range theorem in
the finite local reciprocity construction. -/
theorem valuationMap_comp_normUnits_range_eq_zmultiples_of_isGalois
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    ((valuationMap K).comp
      (MonoidHom.toAdditive (normUnits K L))).range =
        AddSubgroup.zmultiples (Module.finrank 𝓀[K] 𝓀[L] : Int) :=
  valuationMap_comp_normUnits_range_eq_zmultiples_of_isSeparable K L

end
end LocalClassFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnramifiedFrobenius
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

namespace LocalFieldTheory

/-!
# Actual unramified Frobenius

The arithmetic Frobenius is first defined as finite-field Frobenius on the
residue extension, then lifted to `Gal(L / K)` through the canonical
residue-action isomorphism for a finite unramified extension.
-/

noncomputable section

universe u

open scoped ValuativeRel
open _root_.LocalFieldTheory.IsNonarchimedeanLocalField

/-- Arithmetic Frobenius of the actual residue-field extension supplied by a
valuation extension. This is finite Galois ramification theory's finite-field Frobenius,
applied to the canonical residue extension `𝓀[L]/𝓀[K]`. -/
noncomputable def residueExtensionArithmeticFrobeniusOfValuationExtension
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L] := by
  letI := Fintype.ofFinite 𝓀[K]
  letI : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  exact FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L]

/-- The arithmetic Frobenius of a finite residue extension raises each residue element to the size
of the base residue field. -/
theorem residueExtensionArithmeticFrobeniusOfValuationExtension_apply
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝓀[L]) :
    residueExtensionArithmeticFrobeniusOfValuationExtension K L x =
      x ^ Nat.card 𝓀[K] := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  change
    FiniteField.frobeniusAlgEquivOfAlgebraic 𝓀[K] 𝓀[L] x =
      x ^ Nat.card 𝓀[K]
  simp [Nat.card_eq_fintype_card]

/-- Arithmetic Frobenius fixes the image of the base residue field. -/
theorem residueExtensionArithmeticFrobeniusOfValuationExtension_preserves_base
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (x : 𝓀[K]) :
    residueExtensionArithmeticFrobeniusOfValuationExtension K L
        (algebraMap 𝓀[K] 𝓀[L] x) =
      algebraMap 𝓀[K] 𝓀[L] x := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  simp [residueExtensionArithmeticFrobeniusOfValuationExtension]

/-- The order of residue arithmetic Frobenius is the degree of the finite residue-field extension. -/
theorem orderOf_residueExtensionArithmeticFrobeniusOfValuationExtension
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    orderOf (residueExtensionArithmeticFrobeniusOfValuationExtension K L) =
      Module.finrank 𝓀[K] 𝓀[L] := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  simpa [residueExtensionArithmeticFrobeniusOfValuationExtension] using
    (FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic
      (K := 𝓀[K]) (L := 𝓀[L]))

/-- For an unramified valued extension, residue arithmetic Frobenius has order equal to the
field-extension degree. -/
theorem orderOf_residueExtensionArithmeticFrobeniusOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    orderOf (residueExtensionArithmeticFrobeniusOfValuationExtension K L) =
      Module.finrank K L := by
  rw [orderOf_residueExtensionArithmeticFrobeniusOfValuationExtension K L,
    LocalFieldTheory.IsNonarchimedeanLocalField.unramifiedValuation_residue_finrank_eq_finrank K L]

/-- Arithmetic Frobenius generates the automorphism group of a finite residue-field extension. -/
theorem residueExtensionArithmeticFrobeniusOfValuationExtension_generates
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)] :
    ∀ σ : 𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L],
      σ ∈ Subgroup.zpowers (residueExtensionArithmeticFrobeniusOfValuationExtension K L) := by
  let := Fintype.ofFinite 𝓀[K]
  let : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := inferInstance
  intro σ
  rcases
      (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
        (K := 𝓀[K]) (L := 𝓀[L])).2 σ with
    ⟨n, hn⟩
  refine ⟨(n : ℕ), ?_⟩
  rw [← hn]
  simp [residueExtensionArithmeticFrobeniusOfValuationExtension]

/-- Actual arithmetic Frobenius in `Gal(L / K)`, obtained by lifting the residue
finite-field Frobenius through the already constructed unramified residue-action
isomorphism. -/
noncomputable def arithmeticFrobeniusOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Gal(L / K) :=
  (galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L).symm
    (residueExtensionArithmeticFrobeniusOfValuationExtension K L)

/-- The unramified Galois-residue equivalence lifts residue arithmetic Frobenius to field arithmetic
Frobenius. -/
@[simp]
theorem galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) =
      residueExtensionArithmeticFrobeniusOfValuationExtension K L := by
  simp [arithmeticFrobeniusOfUnramifiedValuation]

/-- The residue action of field arithmetic Frobenius is residue arithmetic Frobenius. -/
@[simp]
theorem galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    galoisGroupResidueAlgEquivOfIsIntegralClosure K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) =
      residueExtensionArithmeticFrobeniusOfValuationExtension K L := by
  simpa [galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_apply]
    using
      galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius
        K L

/-- Field arithmetic Frobenius acts on residues by raising them to the size of the base residue
field. -/
theorem galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    (x : 𝓀[L]) :
    galoisGroupResidueAlgEquivOfIsIntegralClosure K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) x =
      x ^ Nat.card 𝓀[K] := by
  rw [galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius]
  exact residueExtensionArithmeticFrobeniusOfValuationExtension_apply K L x

/-- Two simple roots over a local domain with the same residue are equal. -/
theorem eq_of_simple_roots_of_residue_eq
    {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {f : Polynomial R} {a b : R}
    (ha : f.IsRoot a) (hb : f.IsRoot b)
    (hres : IsLocalRing.residue R b = IsLocalRing.residue R a)
    (hderiv : IsUnit (f.derivative.eval a)) :
    b = a := by
  let q : Polynomial R := f /ₘ (Polynomial.X - Polynomial.C a)
  have hfactor : (Polynomial.X - Polynomial.C a) * q = f := by
    dsimp [q]
    rw [Polynomial.mul_divByMonic_eq_iff_isRoot]
    exact ha
  have hqEval : q.eval a = f.derivative.eval a := by
    simpa [q] using
      ValuationTheory.DiscreteValuationField.divByMonic_X_sub_C_eval_eq_derivative_eval f a
  have hqUnit : IsUnit (q.eval a) := by
    simpa [hqEval] using hderiv
  have hqResidue :
      IsLocalRing.residue R (q.eval b) =
        IsLocalRing.residue R (q.eval a) := by
    calc
      IsLocalRing.residue R (q.eval b) =
          (q.map (IsLocalRing.residue R)).eval
            (IsLocalRing.residue R b) := by
        exact (Polynomial.eval_map_apply
          (f := IsLocalRing.residue R) (p := q) b).symm
      _ = (q.map (IsLocalRing.residue R)).eval
            (IsLocalRing.residue R a) := by rw [hres]
      _ = IsLocalRing.residue R (q.eval a) := by
        exact Polynomial.eval_map_apply
          (f := IsLocalRing.residue R) (p := q) a
  have hqResidueNe : IsLocalRing.residue R (q.eval b) ≠ 0 := by
    rw [hqResidue]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit (q.eval a)).2 hqUnit
  have hqNe : q.eval b ≠ 0 := by
    intro hzero
    exact hqResidueNe (by rw [hzero, map_zero])
  have hmul : (b - a) * q.eval b = 0 := by
    have hbEval : ((Polynomial.X - Polynomial.C a) * q).eval b = 0 := by
      rw [hfactor]
      exact Polynomial.IsRoot.def.mp hb
    simpa [Polynomial.eval_mul, Polynomial.eval_sub] using hbEval
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hqNe)

/-- Arithmetic Frobenius sends a primitive root of unity of order prime to the
base residue cardinality to its residue-cardinality power. -/
theorem arithmeticFrobeniusOfUnramifiedValuation_apply_primitiveRoot
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]
    {n : Nat} {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (hcoprime : (Nat.card 𝓀[K]).Coprime n) :
    arithmeticFrobeniusOfUnramifiedValuation K L ζ =
      ζ ^ Nat.card 𝓀[K] := by
  classical
  let := Fintype.ofFinite 𝓀[K]
  obtain ⟨d, hp, hcard⟩ :=
    FiniteField.card 𝓀[K] (ringChar 𝓀[K])
  have hpCard : ringChar 𝓀[K] ∣ Nat.card 𝓀[K] := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self (ringChar 𝓀[K]) d.ne_zero
  have hnChar : ¬ringChar 𝓀[K] ∣ n :=
    hp.coprime_iff_not_dvd.mp (hcoprime.coprime_dvd_left hpCard)
  have hnK : (n : 𝓀[K]) ≠ 0 := by
    intro hzero
    exact hnChar ((ringChar.spec 𝓀[K] n).mp hzero)
  have hnL : (n : 𝓀[L]) ≠ 0 := by
    intro hzero
    apply hnK
    apply (algebraMap 𝓀[K] 𝓀[L]).injective
    calc
      algebraMap 𝓀[K] 𝓀[L] (n : 𝓀[K]) = (n : 𝓀[L]) := map_natCast _ n
      _ = 0 := hzero
      _ = algebraMap 𝓀[K] 𝓀[L] 0 := (map_zero _).symm
  have hn : n ≠ 0 := by
    intro hzero
    exact hnK (by simp [hzero])
  have hζIntegral : IsIntegral 𝒪[K] ζ := by
    apply IsIntegral.of_pow (Nat.pos_iff_ne_zero.mpr hn)
    rw [hζ.pow_eq_one]
    exact isIntegral_one
  rcases
      (IsIntegralClosure.isIntegral_iff
        (A := 𝒪[L]) (R := 𝒪[K]) (B := L)).1 hζIntegral with
    ⟨a, ha⟩
  change (a : L) = ζ at ha
  let φ : Gal(L / K) :=
    arithmeticFrobeniusOfUnramifiedValuation K L
  let b : 𝒪[L] :=
    galoisGroupIntegerRingEquivOfIsIntegralClosure K L φ a
  let c : 𝒪[L] := a ^ Nat.card 𝓀[K]
  let f : Polynomial 𝒪[L] := Polynomial.X ^ n - 1
  have haPow : a ^ n = 1 := by
    apply 𝒪[L].subtype_injective
    change (a : L) ^ n = 1
    rw [ha]
    exact hζ.pow_eq_one
  have hbPow : b ^ n = 1 := by
    have hφa : φ (a : L) ^ n = 1 := by
      rw [ha]
      simpa using congrArg φ hζ.pow_eq_one
    apply 𝒪[L].subtype_injective
    simpa [b] using hφa
  have hcPow : c ^ n = 1 := by
    change (a ^ Nat.card 𝓀[K]) ^ n = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, haPow, one_pow]
  have hbRoot : f.IsRoot b := by
    rw [Polynomial.IsRoot.def]
    simp [f, hbPow]
  have hcRoot : f.IsRoot c := by
    rw [Polynomial.IsRoot.def]
    simp [f, hcPow]
  have hres :
      IsLocalRing.residue 𝒪[L] b =
        IsLocalRing.residue 𝒪[L] c := by
    calc
      IsLocalRing.residue 𝒪[L] b =
          galoisGroupResidueAlgEquivOfIsIntegralClosure K L φ
            (IsLocalRing.residue 𝒪[L] a) := by
        exact
          (galoisGroupResidueFieldEquivOfIsIntegralClosure_residue
            K L φ a).symm
      _ = (IsLocalRing.residue 𝒪[L] a) ^ Nat.card 𝓀[K] := by
        simpa [φ] using
          galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply
            K L (IsLocalRing.residue 𝒪[L] a)
      _ = IsLocalRing.residue 𝒪[L] c := by
        simp [c]
  have hnUnit : IsUnit (n : 𝒪[L]) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (n : 𝒪[L])).1
    simpa using hnL
  have hcUnit : IsUnit c :=
    IsUnit.of_pow_eq_one hcPow hn
  have hderiv : IsUnit (f.derivative.eval c) := by
    simpa [f, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Polynomial.eval_mul] using
      hnUnit.mul (hcUnit.pow (n - 1))
  have hbc : b = c :=
    eq_of_simple_roots_of_residue_eq hcRoot hbRoot hres hderiv
  have hval := congrArg (fun x : 𝒪[L] => (x : L)) hbc
  have hval' :
      φ (a : L) = (a : L) ^ Nat.card 𝓀[K] := by
    simpa [b, c] using hval
  change φ ζ = ζ ^ Nat.card 𝓀[K]
  calc
    φ ζ = φ (a : L) := by rw [ha]
    _ = (a : L) ^ Nat.card 𝓀[K] := hval'
    _ = ζ ^ Nat.card 𝓀[K] := by rw [ha]

/-- Arithmetic Frobenius in an unramified Galois extension has order equal to the extension degree. -/
theorem orderOf_arithmeticFrobeniusOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    orderOf (arithmeticFrobeniusOfUnramifiedValuation K L) =
      Module.finrank K L := by
  have horder :=
    (galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L).orderOf_eq
      (arithmeticFrobeniusOfUnramifiedValuation K L)
  rw [galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius]
    at horder
  exact horder.symm.trans
    (orderOf_residueExtensionArithmeticFrobeniusOfUnramifiedValuation K L)

/-- Arithmetic Frobenius generates the Galois group of a finite unramified extension. -/
theorem arithmeticFrobeniusOfUnramifiedValuation_generates
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    ∀ σ : Gal(L / K),
      σ ∈ Subgroup.zpowers (arithmeticFrobeniusOfUnramifiedValuation K L) := by
  intro σ
  let e := galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure K L
  rcases residueExtensionArithmeticFrobeniusOfValuationExtension_generates K L (e σ) with
    ⟨i, hi⟩
  refine ⟨i, ?_⟩
  apply e.injective
  simpa [e, map_zpow,
    galoisGroupEquivResidueAlgEquivOfUnramifiedValuationOfIsIntegralClosure_arithmeticFrobenius]
    using hi

/-- The subgroup of integral powers of arithmetic Frobenius is the full Galois group. -/
theorem arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Subgroup.zpowers (arithmeticFrobeniusOfUnramifiedValuation K L) = ⊤ := by
  ext σ
  simp [arithmeticFrobeniusOfUnramifiedValuation_generates K L σ]

/-- The Galois group of a finite unramified extension is cyclic. -/
theorem isCyclic_galoisGroup_of_unramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    IsCyclic Gal(L / K) := by
  rw [isCyclic_iff_exists_zpowers_eq_top]
  exact ⟨arithmeticFrobeniusOfUnramifiedValuation K L,
    arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L⟩

/-- The order of the actual unramified Galois group is the degree. This is the
cardinality consequence of the normalized Frobenius construction: arithmetic
Frobenius has order `[L : K]` and generates `Gal(L/K)`. -/
theorem galoisGroup_card_eq_finrank_of_unramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Nat.card Gal(L / K) = Module.finrank K L := by
  have hcard :=
    orderOf_eq_card_of_zpowers_eq_top
      (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)
  exact hcard.symm.trans (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)

/-- A `ZMod` model of the unramified Galois group obtained from cyclicity and
the order of arithmetic Frobenius. This equivalence does not prescribe which
generator maps to `1`; the normalized model below does. -/
noncomputable def galoisGroupEquivZModOfUnramifiedValuation
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Gal(L / K) ≃* Multiplicative (ZMod (Module.finrank K L)) := by
  letI : IsCyclic Gal(L / K) :=
    isCyclic_galoisGroup_of_unramifiedValuation K L
  exact (galoisGroup_card_eq_finrank_of_unramifiedValuation K L) ▸
    (zmodCyclicMulEquiv (G := Gal(L / K)) inferInstance).symm

/-- Internal quotient construction for a specified additive generator. The
public local-field API below supplies `horder` and `hgen` from the already proved
Frobenius source lemmas, so these hypotheses are not exposed as new endpoints. -/
 noncomputable def zmodAddEquivOfGenerator {A : Type*} [AddGroup A]
    (g : A) {n : Nat} (horder : addOrderOf g = n)
    (hgen : AddSubgroup.zmultiples g = ⊤) :
    ZMod n ≃+ A := by
  let f : { f : ℤ →+ A // f n = 0 } :=
    ⟨zmultiplesHom A g, by
      rw [← horder]
      simp [zmultiplesHom_apply]⟩
  refine AddEquiv.ofBijective (ZMod.lift n f) ⟨?_, ?_⟩
  · rw [ZMod.lift_injective]
    intro m hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show f.1 m = (m : ℤ) • g by rfl] at hm
    rw [← horder]
    exact (addOrderOf_dvd_iff_zsmul_eq_zero (x := g)).mpr hm
  · intro x
    have hx : x ∈ AddSubgroup.zmultiples g := by
      rw [hgen]
      exact AddSubgroup.mem_top x
    rcases hx with ⟨i, hi⟩
    exact ⟨(i : ZMod n), by simpa [f, ZMod.lift_coe] using hi⟩

private theorem zmodAddEquivOfGenerator_apply_one {A : Type*} [AddGroup A]
    (g : A) {n : Nat} (horder : addOrderOf g = n)
    (hgen : AddSubgroup.zmultiples g = ⊤) :
    zmodAddEquivOfGenerator g horder hgen (1 : ZMod n) = g := by
  unfold zmodAddEquivOfGenerator
  dsimp [AddEquiv.ofBijective, Equiv.ofBijective]
  let f : { f : ℤ →+ A // f n = 0 } :=
    ⟨zmultiplesHom A g, by
      rw [← horder]
      simp [zmultiplesHom_apply]⟩
  change (ZMod.lift n f) (1 : ZMod n) = g
  have hcast : Int.castAddHom (ZMod n) (1 : ℤ) = (1 : ZMod n) := by
    simp [Int.castAddHom]
  rw [← hcast, ZMod.lift_castAddHom]
  simp [f, zmultiplesHom_apply]

 lemma additive_zmultiples_eq_top_of_zpowers_eq_top {G : Type*} [Group G]
    (g : G) (hgen : Subgroup.zpowers g = ⊤) :
    AddSubgroup.zmultiples (Additive.ofMul g) = ⊤ := by
  ext x
  constructor
  · intro _
    exact AddSubgroup.mem_top x
  · intro _
    change x ∈ (AddSubgroup.zmultiples (Additive.ofMul g) : Set (Additive G))
    rw [← ofMul_image_zpowers_eq_zmultiples_ofMul]
    refine ⟨Additive.toMul x, ?_, rfl⟩
    rw [hgen]
    exact Subgroup.mem_top (Additive.toMul x)

 noncomputable def zmodCyclicMulEquivOfGenerator {G : Type*} [Group G]
    (g : G) {n : Nat} (horder : orderOf g = n)
    (hgen : Subgroup.zpowers g = ⊤) :
    Multiplicative (ZMod n) ≃* G :=
  AddEquiv.toMultiplicative <|
    zmodAddEquivOfGenerator (Additive.ofMul g)
      (by simpa [addOrderOf_ofMul_eq_orderOf] using horder)
      (additive_zmultiples_eq_top_of_zpowers_eq_top g hgen)

private theorem zmodCyclicMulEquivOfGenerator_apply_one {G : Type*} [Group G]
    (g : G) {n : Nat} (horder : orderOf g = n)
    (hgen : Subgroup.zpowers g = ⊤) :
    zmodCyclicMulEquivOfGenerator g horder hgen
      (Multiplicative.ofAdd (1 : ZMod n)) = g := by
  unfold zmodCyclicMulEquivOfGenerator
  change Additive.toMul
      (zmodAddEquivOfGenerator (Additive.ofMul g)
        (by simpa [addOrderOf_ofMul_eq_orderOf] using horder)
        (additive_zmultiples_eq_top_of_zpowers_eq_top g hgen) (1 : ZMod n)) = g
  rw [zmodAddEquivOfGenerator_apply_one]
  rfl

/-- The generator-normalized ZMod model of the actual unramified Galois group.
Unlike `galoisGroupEquivZModOfUnramifiedValuation`, this quotient construction uses
the specified arithmetic Frobenius as the generator, following the normalized Frobenius construction before the uniformizer/Frobenius calculation. -/
noncomputable def galoisGroupEquivZModOfUnramifiedValuationNormalized
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    Gal(L / K) ≃* Multiplicative (ZMod (Module.finrank K L)) :=
  (zmodCyclicMulEquivOfGenerator
    (arithmeticFrobeniusOfUnramifiedValuation K L)
    (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)
    (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)).symm

/-- The normalized equivalence from the unramified Galois group to `ZMod` sends arithmetic Frobenius
to one. -/
@[simp]
theorem galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] :
    galoisGroupEquivZModOfUnramifiedValuationNormalized K L
        (arithmeticFrobeniusOfUnramifiedValuation K L) =
      Multiplicative.ofAdd (1 : ZMod (Module.finrank K L)) := by
  let e :=
    zmodCyclicMulEquivOfGenerator
      (arithmeticFrobeniusOfUnramifiedValuation K L)
      (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)
      (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)
  change e.symm (arithmeticFrobeniusOfUnramifiedValuation K L) =
    Multiplicative.ofAdd (1 : ZMod (Module.finrank K L))
  rw [← zmodCyclicMulEquivOfGenerator_apply_one
    (arithmeticFrobeniusOfUnramifiedValuation K L)
    (orderOf_arithmeticFrobeniusOfUnramifiedValuation K L)
    (arithmeticFrobeniusOfUnramifiedValuation_zpowers_eq_top K L)]
  exact e.symm_apply_apply _

/-- Power form of the generator-normalized Frobenius model.  This is the
Frobenius-side model used before composing with the
valuation quotient. -/
@[simp]
theorem galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius_zpow
    (K L : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] [Module.Finite 𝒪[K] 𝒪[L]]
    [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] (m : Int) :
    galoisGroupEquivZModOfUnramifiedValuationNormalized K L
        ((arithmeticFrobeniusOfUnramifiedValuation K L) ^ m) =
      Multiplicative.ofAdd (m : ZMod (Module.finrank K L)) := by
  rw [map_zpow, galoisGroupEquivZModOfUnramifiedValuationNormalized_arithmeticFrobenius]
  rw [← ofAdd_zsmul]
  simp [zsmul_eq_mul]

end
end LocalFieldTheory

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PrincipalUnitPadicAction.PadicReductionContinuous
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Continuity of reduction of p-adic integers

Reduction modulo `p^n` has open kernel and is continuous for the discrete
topology on the quotient. This source has no local-field dependencies.
-/

namespace LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

/-- The kernel of reduction `Z_p -> ZMod (p^n)` is open. -/
theorem isOpen_ker_padicIntToZModPow
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsOpen
      ((RingHom.ker (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) :
        Ideal ℤ_[p]) : Set ℤ_[p]) := by
  rw [PadicInt.ker_toZModPow]
  have hp0 : (p : ℝ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hr : (p : ℝ) ^ (-n : ℤ) ≠ 0 := zpow_ne_zero (-n : ℤ) hp0
  have hball :
      IsOpen (Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ))) :=
    IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) hr
  have heq :
      ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) =
        Metric.closedBall (0 : ℤ_[p]) ((p : ℝ) ^ (-n : ℤ)) := by
    ext x
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x n).symm
  rw [heq]
  exact hball

/-- Reduction of p-adic integers modulo `p^n` is continuous for the
discrete topology on the target. -/
theorem Internal.continuous_padicIntToZModPow
    (p : ℕ) [Fact p.Prime] (n : ℕ) :
    @Continuous ℤ_[p] (ZMod (p ^ n))
      (inferInstance : TopologicalSpace ℤ_[p]) ⊥
      (PadicInt.toZModPow n : ℤ_[p] → ZMod (p ^ n)) := by
  let : TopologicalSpace (ZMod (p ^ n)) := ⊥
  let : DiscreteTopology (ZMod (p ^ n)) := ⟨rfl⟩
  apply continuous_of_continuousAt_zero
    (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n))
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ n)), map_zero, Filter.tendsto_pure]
  exact (isOpen_ker_padicIntToZModPow p n).mem_nhds
    (RingHom.ker (PadicInt.toZModPow n)).zero_mem

end LocalFieldTheory.DiscreteValuationField.CompleteDVF.higherPrincipalUnitGroup

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.FieldUnitLogUniqueness
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Uniqueness of logarithms on local-field units

This module isolates the torsion and unit-decomposition argument used to prove
that an extension of the principal-unit logarithm is determined by its value
on a uniformizer.
-/

noncomputable section

universe u

open ValuationTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace MultiplicativeIntegerValuation

variable {K : Type u} [Field K]

/-- In a complete discretely valued field with finite residue field, `q - 1`
is nonzero. -/
theorem residueField_card_sub_one_ne_zero
    (F : CompleteDVF K) [Finite F.residueField] :
    Nat.card F.residueField - 1 ≠ 0 := by
  classical
  let := Fintype.ofFinite F.residueField
  have hunitpos : 0 < Fintype.card F.residueFieldˣ :=
    Fintype.card_pos_iff.mpr ⟨1⟩
  have hpos : 0 < Nat.card F.residueField - 1 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units] using hunitpos
  exact ne_of_gt hpos

/-- A Teichmüller factor in the field-unit decomposition has order dividing
the residue-field cardinality minus one. -/
theorem residueRootsOfUnity_fieldUnitHom_pow_card_sub_one_eq_one
    (F : CompleteDVF K) [Finite F.residueField]
    (ζ : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (ζ : F.valuationSubringˣ)) ^ (Nat.card F.residueField - 1) = 1 := by
  have hζ :
      (ζ : F.valuationSubringˣ) ^ (Nat.card F.residueField - 1) = 1 :=
    ζ.property
  let ι :=
    CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
  calc
    ι (ζ : F.valuationSubringˣ) ^ (Nat.card F.residueField - 1) =
        ι ((ζ : F.valuationSubringˣ) ^ (Nat.card F.residueField - 1)) :=
      (ι.map_pow (ζ : F.valuationSubringˣ)
        (Nat.card F.residueField - 1)).symm
    _ = ι 1 := by rw [hζ]
    _ = 1 := ι.map_one

/-- Every homomorphism from field units to a torsion-free additive group kills
the Teichmüller factor in the field-unit decomposition. -/
theorem monoidHom_toMultiplicative_residueRoot_eq_one
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (F : CompleteDVF K) [Finite F.residueField]
    (φ : Kˣ →* Multiplicative A)
    (ζ : CompleteDVF.higherPrincipalUnitGroup.residueRootsOfUnityGroup F) :
    φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (ζ : F.valuationSubringˣ)) = 1 := by
  apply (pow_eq_one_iff_left
    (M := Multiplicative A)
    (a := φ
      (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
        (ζ : F.valuationSubringˣ)))
    (residueField_card_sub_one_ne_zero (K := K) F)).1
  calc
    φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) ^ (Nat.card F.residueField - 1) =
        φ ((CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) ^ (Nat.card F.residueField - 1)) :=
      (φ.map_pow _ _).symm
    _ = φ 1 := by
      rw [residueRootsOfUnity_fieldUnitHom_pow_card_sub_one_eq_one (K := K) F ζ]
    _ = 1 := φ.map_one

/-- A homomorphism on field units with torsion-free additive target is
determined by its values on principal units and on a chosen uniformizer. -/
theorem monoidHom_toMultiplicative_ext_of_agree_principalUnits_and_uniformizer
    {A : Type*} [AddCommGroup A] [IsAddTorsionFree A]
    (F : CompleteDVF K) [Finite F.residueField]
    (V : MultiplicativeIntegerValuation Kˣ)
    (hzero :
      ∀ y : Kˣ, y ∈ V.zeroSubgroup ↔
        ∃ u : F.valuationSubringˣ,
          CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F u = y)
    {ϖ : Kˣ} (hϖ : V.IsUniformizer ϖ)
    (φ ψ : Kˣ →* Multiplicative A)
    (hprincipal :
      ∀ u : (CompleteDVF.higherPrincipalUnitGroup F) 1,
        φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (u : F.valuationSubringˣ)) =
          ψ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
            (u : F.valuationSubringˣ)))
    (huniformizer : φ ϖ = ψ ϖ) :
    φ = ψ := by
  ext x
  rcases
      CompleteDVF.higherPrincipalUnitGroup.exists_roots_principalUnit_uniformizer_zpow
        (F := F) V hzero hϖ x with
    ⟨ζ, p, m, hx⟩
  rw [hx]
  have hζφ :
      φ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) = 1 :=
    monoidHom_toMultiplicative_residueRoot_eq_one (K := K) F φ ζ
  have hζψ :
      ψ (CompleteDVF.higherPrincipalUnitGroup.valuationSubringUnitFieldUnitHom F
          (ζ : F.valuationSubringˣ)) = 1 :=
    monoidHom_toMultiplicative_residueRoot_eq_one (K := K) F ψ ζ
  have hϖm : φ (ϖ ^ m) = ψ (ϖ ^ m) := by
    rw [map_zpow, map_zpow, huniformizer]
  simp [hζφ, hζψ, hprincipal p, hϖm]

end MultiplicativeIntegerValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.WithZeroValuationTopology
section
















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/













set_option autoImplicit false

/-!
# The direct topology of a standard multiplicative integer valuation

This file transfers completeness from the actual-range restriction of a
complete discrete valuation back to the topology obtained directly from
`Valued.mk' v`.
-/

noncomputable section

universe u

open Filter
open scoped Valued
open LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace LocalFieldTheory.DiscreteValuationField
namespace WithZeroValuationTopology

variable {K : Type u} [Field K]

/-- The complete-DVF package attached to a standard `ℤᵐ⁰`-valued complete
discrete valuation. -/
def completeDVF
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [Valuation.IsCompleteDiscrete v] : CompleteDVF.{u, 0} K where
  ValueGroup := WithZero (Multiplicative ℤ)
  valuation := v
  instCompleteDiscrete := inferInstance

/-- Restricting a standard `ℤᵐ⁰`-valued valuation to its actual range does not
change the uniform structure on the field. -/
theorem valuedMk_uniformSpace_eq_mrangeRestrict
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [Valuation.IsCompleteDiscrete v] :
    (Valued.mk' v).toUniformSpace =
      (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued (completeDVF v)).toUniformSpace := by
  let w :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict
      (completeDVF v)
  have hequiv : v.IsEquiv w := by
    intro x y
    rw [← Subtype.coe_le_coe]
    rfl
  change (Valued.mk' v).toUniformSpace = (Valued.mk' w).toUniformSpace
  apply le_antisymm
  · rw [le_iff_uniformContinuous_id]
    simpa using hequiv.symm.uniformContinuous
  · rw [le_iff_uniformContinuous_id]
    simpa using hequiv.uniformContinuous

/-- A standard complete discrete valuation with finite residue field makes the
field complete for the topology obtained directly from `Valued.mk' v`. -/
theorem completeSpace_ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    letI : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    CompleteSpace K := by
  let F : CompleteDVF.{u, 0} K := completeDVF v
  let direct : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let restrictedNormed : NontriviallyNormedField K :=
    _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField F
  have : Finite F.residueField := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance
  have hcomplete : @CompleteSpace K restrictedNormed.toUniformSpace := by
    exact _root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_completeSpace_of_residueField_finite F
  have huniform : direct.toUniformSpace = restrictedNormed.toUniformSpace := by
    change
      (Valued.mk' v).toUniformSpace =
        (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField
          (completeDVF v)).toUniformSpace
    calc
      (Valued.mk' v).toUniformSpace =
          (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrictValued
            (completeDVF v)).toUniformSpace :=
        valuedMk_uniformSpace_eq_mrangeRestrict v
      _ =
          (_root_.LocalFieldTheory.DiscreteValuationField.CompleteDVF.mrangeRestrict_nontriviallyNormedField
            (completeDVF v)).toUniformSpace := by
        rfl
  let : Valued K (WithZero (Multiplicative ℤ)) := direct
  change @CompleteSpace K direct.toUniformSpace
  rw [huniform]
  exact hcomplete

end WithZeroValuationTopology
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PadicLinearOfContinuous
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Continuous additive maps of p-adic modules are p-adic linear

This is the density argument used explicitly in the local-field structure theory,
the field-unit structure theorem: compatibility with ordinary integral powers, together with
continuity of the p-adic scalar orbit, forces compatibility with every
p-adic scalar.
-/

noncomputable section

namespace LocalFieldTheory.DiscreteValuationField

/-- Turn a topological group equivalence whose source is an additive group
written multiplicatively into the inverse topological additive equivalence. -/
noncomputable def continuousAddEquivOfMultiplicativeSource
    {C G : Type*} [AddZeroClass C] [MulOneClass G]
    [TopologicalSpace C] [TopologicalSpace G]
    (e : Multiplicative C ≃ₜ* G) : Additive G ≃ₜ+ C :=
  { (MulEquiv.toAdditiveRight e.toMulEquiv).symm with
    continuous_toFun := e.continuous_invFun
    continuous_invFun := e.continuous_toFun }

/-- Turn a topological additive equivalence into the corresponding
topological multiplicative equivalence after tagging the source
multiplicatively. -/
noncomputable def continuousMulEquivOfAdditiveTarget
    {C G : Type*} [AddZeroClass C] [MulOneClass G]
    [TopologicalSpace C] [TopologicalSpace G]
    (e : C ≃ₜ+ Additive G) : Multiplicative C ≃ₜ* G :=
  { e.toAddEquiv.toMultiplicativeLeft with
    continuous_toFun := e.continuous_toFun
    continuous_invFun := e.continuous_invFun }

variable {p : ℕ} [Fact p.Prime]
variable {A B : Type*}
variable [TopologicalSpace A] [TopologicalSpace B]
variable [AddCommMonoid A] [AddCommMonoid B]
variable [Module ℤ_[p] A] [Module ℤ_[p] B]
variable [ContinuousSMul ℤ_[p] A] [ContinuousSMul ℤ_[p] B]
variable [T2Space B]

/-- A continuous additive homomorphism between topological `Z_p`-modules is
`Z_p`-linear.  The proof checks natural scalars and extends over the dense
copy of `ℕ` in `Z_p`. -/
theorem map_padicInt_smul_of_continuous
    (f : A →+ B) (hf : Continuous f) (a : ℤ_[p]) (x : A) :
    f (a • x) = a • f x := by
  have hleft : Continuous (fun z : ℤ_[p] => f (z • x)) :=
    hf.comp (continuous_id.smul continuous_const)
  have hright : Continuous (fun z : ℤ_[p] => z • f x) :=
    continuous_id.smul continuous_const
  have hclosed : IsClosed {z : ℤ_[p] | f (z • x) = z • f x} :=
    isClosed_eq hleft hright
  refine PadicInt.denseRange_natCast.induction_on a hclosed ?_
  intro n
  simp only [Nat.cast_smul_eq_nsmul, map_nsmul]

/-- Package the preceding density argument as a linear equivalence. -/
noncomputable def padicLinearEquivOfContinuousAddEquiv
    (e : A ≃+ B) (he : Continuous e) : A ≃ₗ[ℤ_[p]] B :=
  { e with
    map_smul' := fun a x =>
      map_padicInt_smul_of_continuous e.toAddMonoidHom he a x }

/-- Every `Z_p`-linear map from a finite Cartesian power of `Z_p` is
continuous when the target has continuous addition and scalar multiplication.
This is the elementary finite-basis continuity step used in the
mixed-characteristic part of the field-unit structure theorem. -/
theorem continuous_padicInt_finPi_linearMap
    {M : Type*} [TopologicalSpace M] [AddCommMonoid M]
    [Module ℤ_[p] M] [ContinuousAdd M] [ContinuousSMul ℤ_[p] M]
    (d : ℕ) (f : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] M) : Continuous f := by
  classical
  have hfun :
      (fun x : Fin d → ℤ_[p] => f x) =
        fun x => ∑ i : Fin d,
          x i • f (Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1) := by
    funext x
    have hx : x = ∑ i : Fin d,
        x i • Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1 :=
      pi_eq_sum_univ' x
    calc
      f x = f (∑ i : Fin d,
          x i • Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1) :=
        congrArg f hx
      _ = ∑ i : Fin d,
          x i • f (Pi.single (M := fun _ : Fin d => ℤ_[p]) i 1) := by
        simp only [map_sum, map_smul]
  change Continuous (fun x : Fin d → ℤ_[p] => f x)
  rw [hfun]
  fun_prop

/-- Finite generation across a short exact sequence, phrased for a
surjective linear map.  This avoids unfolding a large ambient module when a
finite kernel and finite quotient are already available. -/
theorem moduleFinite_of_surjective_of_ker
    {R M N : Type*} [Ring R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f)
    [Module.Finite R N] [Module.Finite R (LinearMap.ker f)] :
    Module.Finite R M := by
  let e : (M ⧸ LinearMap.ker f) ≃ₗ[R] N :=
    f.quotKerEquivOfSurjective hf
  let : Module.Finite R (M ⧸ LinearMap.ker f) :=
    Module.Finite.equiv e.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.IwasawaIndexing
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Topological structure of local-field units: reindexing the Iwasawa product

The equal-characteristic proof naturally indexes copies of `ℤ_[p]` by a
positive integer prime to `p` and a residue-field basis vector.  This file
records that, when the basis is nonempty, this is exactly a countable product.
-/

noncomputable section

namespace LocalFieldTheory.DiscreteValuationField

/-- Positive degrees prime to `p`, as used in the Iwasawa product. -/
def IwasawaDegree (p : ℕ) := {n : ℕ // 1 ≤ n ∧ Nat.Coprime n p}

/-- A prime-to-`p` degree together with a residue-field basis coordinate. -/
abbrev IwasawaIndex (p f : ℕ) := IwasawaDegree p × Fin f

/-- The degrees `1 + pk` give an infinite sequence of pairwise distinct
positive degrees prime to `p`. -/
def iwasawaDegreeEmbedding (p : ℕ) (hp : 0 < p) : ℕ ↪ IwasawaDegree p where
  toFun k :=
    ⟨1 + p * k, by
      constructor
      · omega
      · exact (Nat.coprime_add_mul_left_left 1 p k).2 (by simp)⟩
  inj' := by
    intro a b h
    have hv : 1 + p * a = 1 + p * b := congrArg Subtype.val h
    apply Nat.mul_left_cancel hp
    exact Nat.add_left_cancel hv

/-- The Iwasawa index is infinite as soon as the finite basis has a vector. -/
theorem infinite_iwasawaIndex (p f : ℕ) (hp : 0 < p) (hf : 0 < f) :
    Infinite (IwasawaIndex p f) := by
  let j : ℕ ↪ IwasawaIndex p f :=
    { toFun := fun k => (iwasawaDegreeEmbedding p hp k, ⟨0, hf⟩)
      inj' := by
        intro a b h
        exact (iwasawaDegreeEmbedding p hp).injective
          (congrArg (fun z : IwasawaIndex p f => z.1) h) }
  exact Infinite.of_injective j j.injective

/-- The index used in the equal-characteristic proof is denumerable. -/
noncomputable def chosenIwasawaIndexEquivNat (p f : ℕ) (hp : 0 < p) (hf : 0 < f) :
    IwasawaIndex p f ≃ ℕ := by
  letI : Infinite (IwasawaIndex p f) := infinite_iwasawaIndex p f hp hf
  letI : Countable (IwasawaDegree p) := by
    unfold IwasawaDegree
    infer_instance
  letI : Countable (IwasawaIndex p f) := by
    change Countable (IwasawaDegree p × Fin f)
    infer_instance
  let d : Denumerable (IwasawaIndex p f) :=
    Classical.choice (nonempty_denumerable (IwasawaIndex p f))
  exact @Denumerable.eqv (IwasawaIndex p f) d

/-- Reindexing the Iwasawa product gives the canonical
`ℤ_[p]^ℕ`, both algebraically and topologically. -/
noncomputable def iwasawaPadicIntProductContinuousAddEquivNat
    (p f : ℕ) [Fact p.Prime] (hp : 0 < p) (hf : 0 < f) :
    (IwasawaIndex p f → ℤ_[p]) ≃ₜ+ (ℕ → ℤ_[p]) := by
  let e := chosenIwasawaIndexEquivNat p f hp hf
  exact ContinuousAddEquiv.mk'
    (Homeomorph.piCongrLeft (Y := fun _ : ℕ => ℤ_[p]) e)
    (by
      intro x y
      apply funext
      intro j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp)

end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.GroupTheory.ContinuousQuotientEquiv
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Continuous equivalences of quotient groups

This module supplies the quotient equivalence induced by a continuous
multiplicative equivalence.  It belongs to the general local-field support
layer and does not depend on the separate pro-\(C\) groups library.
-/

open scoped Topology

noncomputable section

namespace LocalFieldTheory.QuotientGroup

universe u v

variable {G : Type u} {H : Type v}
variable [Group G] [TopologicalSpace G]
variable [Group H] [TopologicalSpace H]

/-- A continuous multiplicative equivalence descends to continuously
equivalent quotients when it maps one normal subgroup onto the other. -/
noncomputable def continuousCongr
    (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
    (e : G ≃ₜ* H) (h : N.map e.toMulEquiv.toMonoidHom = M) :
    G ⧸ N ≃ₜ* H ⧸ M := by
  let eAlg : G ⧸ N ≃* H ⧸ M :=
    QuotientGroup.congr (G' := N) (H' := M) e.toMulEquiv h
  refine
    { toMulEquiv := eAlg
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · refine (QuotientGroup.isQuotientMap_mk N).continuous_iff.2 ?_
    change Continuous fun x : G => QuotientGroup.mk' M (e x)
    exact continuous_quotient_mk'.comp e.continuous_toFun
  · refine (QuotientGroup.isQuotientMap_mk M).continuous_iff.2 ?_
    have hsymm : M.map e.symm.toMulEquiv.toMonoidHom = N :=
      (Subgroup.map_symm_eq_iff_map_eq (K := N) (H := M)
        (e := e.toMulEquiv)).mpr h
    change Continuous fun y : H => QuotientGroup.mk' N (e.symm y)
    exact continuous_quotient_mk'.comp e.symm.continuous_toFun

/-- The descended equivalence acts on quotient classes through the original
equivalence. -/
@[simp] theorem continuousCongr_mk
    (N : Subgroup G) (M : Subgroup H) [N.Normal] [M.Normal]
    (e : G ≃ₜ* H) (h : N.map e.toMulEquiv.toMonoidHom = M) (g : G) :
    continuousCongr N M e h (QuotientGroup.mk' N g) =
      QuotientGroup.mk' M (e g) :=
  rfl

end LocalFieldTheory.QuotientGroup

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.PolynomialRootProximity
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# A root-proximity estimate over a discrete valuation ring

If a monic polynomial splits over a discrete valuation ring, one of its
roots is at least as close to a given point as the polynomial value, after
accounting for the derivative at that root.  The proof selects a root of
maximal additive valuation and compares the remaining factors by the
ultrametric inequality.

Repeated roots and zero derivative values are allowed; the statement is in
`ℕ∞`, so the estimate also covers infinite additive valuations.
-/

noncomputable section

open scoped Polynomial

universe u

namespace Polynomial.Splits

private theorem addVal_multiset_prod_le
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {α : Type*} (s : Multiset α) (f g : α → R)
    (h :
      ∀ z ∈ s,
        IsDiscreteValuationRing.addVal R (f z) ≤
          IsDiscreteValuationRing.addVal R (g z)) :
    IsDiscreteValuationRing.addVal R ((s.map f).prod) ≤
      IsDiscreteValuationRing.addVal R ((s.map g).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
      simp
  | @cons z s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_cons, Multiset.prod_cons,
        IsDiscreteValuationRing.addVal_mul,
        IsDiscreteValuationRing.addVal_mul]
      apply add_le_add
      · exact h z (by simp)
      · apply ih
        intro t ht
        exact h t (by simp [ht])

/-- Let `p` be a nonconstant monic polynomial that splits over a discrete
valuation ring.  For every `x`, some root `y` satisfies

`v(p(x)) ≤ v(x - y) + v(p'(y))`.

Choosing `y` with maximal `v(x-y)` makes every other factor `x-z` no deeper
than `y-z`; multiplying those inequalities gives the result. -/
theorem exists_root_addVal_eval_le_sub_add_derivative
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (p : R[X]) (hs : p.Splits) (hm : p.Monic)
    (hdeg : p.natDegree ≠ 0) (x : R) :
    ∃ y, y ∈ p.roots ∧
      IsDiscreteValuationRing.addVal R (p.eval x) ≤
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R (p.derivative.eval y) := by
  classical
  have hroots : p.roots ≠ 0 := by
    intro hzero
    apply hdeg
    simpa [hzero] using hs.natDegree_eq_card_roots
  obtain ⟨y, hy, hymax⟩ :=
    Multiset.exists_max_image
      (s := p.roots)
      (fun z => IsDiscreteValuationRing.addVal R (x - z)) hroots
  have hfactor :
      ∀ z ∈ p.roots.erase y,
        IsDiscreteValuationRing.addVal R (x - z) ≤
          IsDiscreteValuationRing.addVal R (y - z) := by
    intro z hz
    have hzroot : z ∈ p.roots :=
      Multiset.mem_of_mem_erase hz
    have hmax :
        IsDiscreteValuationRing.addVal R (x - z) ≤
          IsDiscreteValuationRing.addVal R (x - y) :=
      hymax z hzroot
    have hneg :
        IsDiscreteValuationRing.addVal R (y - x) =
          IsDiscreteValuationRing.addVal R (x - y) := by
      have hsub : y - x = -(x - y) := by ring
      rw [hsub, (IsDiscreteValuationRing.addVal R).map_neg]
    have hmax' :
        IsDiscreteValuationRing.addVal R (x - z) ≤
          IsDiscreteValuationRing.addVal R (y - x) := by
      rw [hneg]
      exact hmax
    have hultra :=
      IsDiscreteValuationRing.addVal_add
        (R := R) (a := y - x) (b := x - z)
    have hsum : (y - x) + (x - z) = y - z := by
      ring
    rw [min_eq_right hmax', hsum] at hultra
    exact hultra
  have hprod :
      IsDiscreteValuationRing.addVal R
          (((p.roots.erase y).map (x - ·)).prod) ≤
        IsDiscreteValuationRing.addVal R
          (((p.roots.erase y).map (y - ·)).prod) :=
    addVal_multiset_prod_le (p.roots.erase y)
      (x - ·) (y - ·) hfactor
  have hroot_prod :
      ((p.roots.map (x - ·)).prod) =
        (x - y) * (((p.roots.erase y).map (x - ·)).prod) := by
    calc
      ((p.roots.map (x - ·)).prod) =
          (((y ::ₘ p.roots.erase y).map (x - ·)).prod) :=
        congrArg (fun s : Multiset R => (s.map (x - ·)).prod)
          (Multiset.cons_erase hy).symm
      _ = (x - y) * (((p.roots.erase y).map (x - ·)).prod) := by
        rw [Multiset.map_cons, Multiset.prod_cons]
  refine ⟨y, hy, ?_⟩
  calc
    IsDiscreteValuationRing.addVal R (p.eval x) =
        IsDiscreteValuationRing.addVal R
          ((p.roots.map (x - ·)).prod) := by
            rw [hs.eval_eq_prod_roots_of_monic hm]
    _ =
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R
            (((p.roots.erase y).map (x - ·)).prod) := by
              rw [hroot_prod, IsDiscreteValuationRing.addVal_mul]
    _ ≤
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R
            (((p.roots.erase y).map (y - ·)).prod) :=
      add_le_add (le_refl _) hprod
    _ =
        IsDiscreteValuationRing.addVal R (x - y) +
          IsDiscreteValuationRing.addVal R
            (p.derivative.eval y) := by
              rw [hs.eval_root_derivative hm hy]

end Polynomial.Splits

end

end
