-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.Topology.Algebra.Valued.ValuativeRel
public import DZ436.P0030
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import DZ436.P0009
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.FieldTheory.Perfect
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Order.Group.Cyclic
public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Data.Int.WithZero
public import Mathlib.RingTheory.Valuation.Archimedean
public import Mathlib.RingTheory.Valuation.RankOne
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import DZ436.P0021

@[expose] public section

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuedTopology
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Valued-field topology and the induced valuative relation

This file records the topology bridge used when a nonarchimedean norm is
turned into a `ValuativeRel`: the topology already carried by a nontrivially
valued field is the valuative topology for that induced relation.
-/

noncomputable section

namespace LocalFieldTheory

open scoped ValuativeRel

universe u v

/-- The topology of a nontrivially valued field is valuative for the
valuative relation induced by its distinguished valuation. -/
theorem isValuativeTopology_of_valued_ofValuation
    (F : Type u) (Γ : Type v)
    [Field F] [LinearOrderedCommGroupWithZero Γ]
    [MulArchimedean Γ] [Valued F Γ]
    [Valuation.IsNontrivial (Valued.v : Valuation F Γ)] :
    letI := ValuativeRel.ofValuation (Valued.v : Valuation F Γ)
    IsValuativeTopology F := by
  let v : Valuation F Γ := Valued.v
  let : ValuativeRel F := ValuativeRel.ofValuation v
  let : v.Compatible := Valuation.Compatible.ofValuation v
  let : ValuativeRel.IsNontrivial F :=
    (ValuativeRel.isNontrivial_iff_isNontrivial v).2 inferInstance
  apply IsValuativeTopology.of_zero
  intro s
  rw [Valued.mem_nhds_zero]
  constructor
  · rintro ⟨δ, hδ⟩
    refine
      ⟨δ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v).symm, ?_⟩
    intro z hz
    apply hδ
    exact
      (ValuativeRel.valuation_lt_symm_orderMonoidIso
        v δ.1 z).1
        (by simpa using hz)
  · rintro ⟨γ, hγ⟩
    refine
      ⟨γ.mapEquiv
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v), ?_⟩
    intro z hz
    apply hγ
    have hz' :
        v.restrict z <
          (ValuativeRel.ValueGroupWithZero.orderMonoidIso v)
            γ.1 := by
      exact hz
    exact
      (ValuativeRel.restrict_lt_orderMonoidIso
        v γ.1 z).1 hz'

end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The canonical topology on a finite extension of a local field

This file packages the spectral norm topology on a finite extension of a
nonarchimedean local field.  The definitions are deliberately explicit: they
let downstream constructions put several finite extensions in one diagram
while using the same topology on every field.
-/

noncomputable section

namespace LocalFieldTheory

open scoped NNReal ValuativeRel

/-- The normed-field structure canonically associated with the native
topology of a nonarchimedean local field. -/
@[reducible]
noncomputable def localFieldNontriviallyNormedField
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : NontriviallyNormedField K := by
  letI : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  letI : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  letI : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  exact Valued.toNontriviallyNormedField
    (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

/-- The native norm obtained from a nonarchimedean local field is
ultrametric.  This is kept as a named companion to
`localFieldNontriviallyNormedField` so that every use of the spectral norm
starts from the same norm and the same ultrametric structure. -/
theorem localFieldIsUltrametricDist
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField K :=
      localFieldNontriviallyNormedField K
    IsUltrametricDist K := by
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  let : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  infer_instance

/-- A finite extension, equipped with the spectral norm extending the native
topology of its nonarchimedean local base field. -/
@[reducible]
noncomputable def finiteExtensionSpectralNormedField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : NontriviallyNormedField L := by
  letI : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  letI : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact spectralNorm.nontriviallyNormedField K L

/-- A finite extension is complete for its canonical spectral norm. -/
theorem finiteExtensionSpectralCompleteSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    CompleteSpace L := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact spectralNorm.completeSpace K L

/-- A finite extension is locally compact for its canonical spectral norm. -/
theorem finiteExtensionSpectralLocallyCompactSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    LocallyCompactSpace L := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact
    (fun (V : Type) [nV : NontriviallyNormedField V]
        [spaceKV : NormedSpace K V] [FiniteDimensional K V] =>
      LocallyCompactSpace.of_finiteDimensional_of_complete K V)
      L (nV := finiteExtensionSpectralNormedField K L)
      (spaceKV := spectralNorm.normedSpace K L)

/-- The spectral norm on a finite extension of a nonarchimedean local field
is ultrametric. -/
theorem finiteExtensionSpectralIsUltrametricDist
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    IsUltrametricDist L := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact
    (fun (F : Type) [nF : NormedField F]
        (h : IsNonarchimedean (norm : F → ℝ)) =>
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm h)
      L (nF := (finiteExtensionSpectralNormedField K L).toNormedField)
      (isNonarchimedean_spectralNorm (K := K) (L := L))

/-- The valuative relation induced by the canonical spectral norm. -/
@[reducible]
noncomputable def finiteExtensionSpectralValuativeRel
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    ValuativeRel L := by
  letI hUltra := finiteExtensionSpectralIsUltrametricDist K L
  exact ValuativeRel.ofValuation
    (NormedField.valuation (K := L)
      (hK := (finiteExtensionSpectralNormedField K L).toNormedField))

/-- A finite extension with the spectral norm is again a nonarchimedean
local field. -/
theorem finiteExtensionSpectralIsNonarchimedeanLocalField
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    IsNonarchimedeanLocalField L := by
  exact
    (fun (F : Type) [nF : NontriviallyNormedField F] [hUltra : IsUltrametricDist F]
        [hCompact : LocallyCompactSpace F] =>
      letI : Valued F ℝ≥0 := NormedField.toValued
      let vL : Valuation F ℝ≥0 := Valued.v
      letI : ValuativeRel F := ValuativeRel.ofValuation vL
      letI : vL.Compatible := Valuation.Compatible.ofValuation vL
      letI : ValuativeRel.IsNontrivial F :=
        (ValuativeRel.isNontrivial_iff_isNontrivial vL).2
          (inferInstanceAs (NormedField.valuation (K := F)).IsNontrivial)
      letI : IsValuativeTopology F :=
        isValuativeTopology_of_valued_ofValuation F ℝ≥0
      show IsNonarchimedeanLocalField F from
        { toIsValuativeTopology := inferInstance
          toLocallyCompactSpace := hCompact
          toIsNontrivial := inferInstance })
      L (nF := finiteExtensionSpectralNormedField K L)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K L)
      (hCompact := finiteExtensionSpectralLocallyCompactSpace K L)

/-- The valuative relation coming from the spectral norm is the canonical
extension of the native valuation on the local base field. -/
theorem finiteExtensionSpectralValuation_hasExtension
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel L := finiteExtensionSpectralValuativeRel K L
    Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L) := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff]
  have hL :=
    (fun (F : Type) [nF : NormedField F] [hUltra : IsUltrametricDist F]
        (y : F) =>
      let v : Valuation F ℝ≥0 := NormedField.valuation (K := F)
      letI : ValuativeRel F := ValuativeRel.ofValuation v
      letI : v.Compatible := Valuation.Compatible.ofValuation v
      (Valuation.vle_one_iff (ValuativeRel.valuation F) (x := y)).symm.trans
        (Valuation.vle_one_iff v (x := y)))
      L (nF := (finiteExtensionSpectralNormedField K L).toNormedField)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K L)
      (algebraMap K L x)
  refine hL.trans ?_
  change spectralNorm K L (algebraMap K L x) ≤ 1 ↔
    ValuativeRel.valuation K x ≤ 1
  rw [spectralNorm_extends (K := K) (L := L) x]
  exact Valued.toNormedField.norm_le_one_iff
    (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

/-- If `E/K` and `L/K` carry their canonical `K`-spectral norms in a
tower `K \to E \to L`, then the given `E`-algebra structure on `L` is a
normed algebra.  In particular, inclusion and norm maps in finite towers are
continuous for one topology on each field. -/
@[reducible]
noncomputable def finiteExtensionSpectralNormedAlgebra
    (K E L : Type) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField E :=
      finiteExtensionSpectralNormedField K E
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    NormedAlgebra E L := by
  letI : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  letI : IsUltrametricDist K := localFieldIsUltrametricDist K
  exact
    (fun (F : Type) [nF : NormedField F] [aKF : NormedAlgebra K F]
        [Algebra F L] [IsScalarTower K F L] =>
      spectralNorm.normedAlgebra' (K := K) F L)
      E (nF := (finiteExtensionSpectralNormedField K E).toNormedField)
      (aKF := spectralNorm.normedAlgebra K E)

/-- In a finite tower equipped throughout with the spectral norms over its
local base, the upper spectral valuation extends the intermediate spectral
valuation. -/
theorem finiteExtensionSpectralValuation_hasExtension_of_tower
    (K E L : Type) [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra E L] [Algebra K L] [IsScalarTower K E L]
    [FiniteDimensional K E] [FiniteDimensional K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    letI : NontriviallyNormedField E :=
      finiteExtensionSpectralNormedField K E
    letI : NontriviallyNormedField L :=
      finiteExtensionSpectralNormedField K L
    letI : ValuativeRel E :=
      finiteExtensionSpectralValuativeRel K E
    letI : ValuativeRel L :=
      finiteExtensionSpectralValuativeRel K L
    Valuation.HasExtension (ValuativeRel.valuation E)
      (ValuativeRel.valuation L) := by
  let : NontriviallyNormedField K :=
    localFieldNontriviallyNormedField K
  let : IsUltrametricDist K := localFieldIsUltrametricDist K
  apply Valuation.HasExtension.ofComapInteger
  ext x
  simp only [Subring.mem_comap, Valuation.mem_integer_iff]
  have hCompare :=
    (fun (F : Type) [nF : NormedField F] [hUltra : IsUltrametricDist F]
        (y : F) =>
      let v : Valuation F ℝ≥0 := NormedField.valuation (K := F)
      letI : ValuativeRel F := ValuativeRel.ofValuation v
      letI : v.Compatible := Valuation.Compatible.ofValuation v
      (Valuation.vle_one_iff (ValuativeRel.valuation F) (x := y)).symm.trans
        (Valuation.vle_one_iff v (x := y)))
  have hL :=
    hCompare L (nF := (finiteExtensionSpectralNormedField K L).toNormedField)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K L)
      (algebraMap E L x)
  have hE :=
    hCompare E (nF := (finiteExtensionSpectralNormedField K E).toNormedField)
      (hUltra := finiteExtensionSpectralIsUltrametricDist K E) x
  refine hL.trans (Iff.trans ?_ hE.symm)
  change spectralNorm K L (algebraMap E L x) ≤ 1 ↔
    spectralNorm K E x ≤ 1
  rw [(spectralNorm.eq_of_tower (K := K) (E := E) (L := L) x).symm]

end LocalFieldTheory

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.Basic
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Local fields

A local-field package here is a chosen complete discretely valued field with
finite residue field.  The topology-first mathlib class remains available
through imports; this file only adds the chosen-valuation API needed downstream.
-/

universe u v w x

namespace LocalFieldTheory.DiscreteValuationField

open ValuationTheory.DiscreteValuationField

/-- A local field with a chosen complete discrete valuation and finite residue field. -/
structure LocalField (K : Type u) [Field K] extends CompleteDVF.{u, v} K where
  /-- The residue field of the chosen complete discrete valuation is finite. -/
  [residueFinite : Finite toCompleteDVF.residueField]

attribute [instance] LocalField.residueFinite

namespace LocalField

variable {K : Type u} [Field K]

/-- The residue field of a local field package. -/
abbrev residueField (F : LocalField.{u, v} K) : Type u :=
  F.toCompleteDVF.residueField

/-- The valuation subring of a local field package. -/
abbrev valuationSubring (F : LocalField.{u, v} K) : Type u :=
  F.toCompleteDVF.valuationSubring

/-- The maximal ideal of the valuation subring. -/
abbrev maximalIdeal (F : LocalField.{u, v} K) : Ideal F.valuationSubring :=
  F.toCompleteDVF.maximalIdeal

/-- The residue map of a local field package. -/
abbrev residueMap (F : LocalField.{u, v} K) :
    RingHom F.valuationSubring F.residueField :=
  F.toCompleteDVF.residueMap

/-- The valuation subring of a local field package is a DVR. -/
theorem valuationSubring_isDiscreteValuationRing
    (F : LocalField.{u, v} K) :
    IsDiscreteValuationRing F.valuationSubring := by
  change IsDiscreteValuationRing F.toCompleteDVF.valuationSubring
  exact F.toCompleteDVF.valuationSubring_isDiscreteValuationRing

/-- The valuation subring of a local field package is Henselian. -/
theorem henselianRing (F : LocalField.{u, v} K) :
    HenselianRing F.valuationSubring F.maximalIdeal :=
  F.toCompleteDVF.henselianRing

/-- A local field package has a uniformizer. -/
theorem exists_uniformizer (F : LocalField.{u, v} K) :
    ∃ pi : F.valuationSubring, F.toCompleteDVF.valuation.IsUniformizer (pi : K) :=
  F.toCompleteDVF.exists_uniformizer

/-- The residue characteristic of a local field. -/
noncomputable abbrev residueCharacteristic (F : LocalField.{u, v} K) : ℕ :=
  ringChar F.residueField

/-- Establishes the inequality `F.residueCharacteristic ≠ 0`. -/
theorem residueCharacteristic_ne_zero (F : LocalField.{u, v} K) :
    F.residueCharacteristic ≠ 0 :=
  CharP.ringChar_ne_zero_of_finite F.residueField

/-- Proves the primality statement `Nat.Prime F.residueCharacteristic`. -/
theorem residueCharacteristic_prime (F : LocalField.{u, v} K) :
    Nat.Prime F.residueCharacteristic := by
  change Nat.Prime (ringChar F.toCompleteDVF.residueField)
  let : NoZeroDivisors F.toCompleteDVF.residueField :=
    GroupWithZero.noZeroDivisors
  exact CharP.prime_ringChar F.toCompleteDVF.residueField

/-- The target has the stated characteristic: `CharP F.residueField F.residueCharacteristic`. -/
instance residueField_charP_residueCharacteristic (F : LocalField.{u, v} K) :
    CharP F.residueField F.residueCharacteristic :=
  ringChar.charP (R := F.residueField)

/-- Registers the mathematical fact `Fact F.residueCharacteristic.Prime` for typeclass inference. -/
instance residueCharacteristic.fact_prime (F : LocalField.{u, v} K) :
    Fact F.residueCharacteristic.Prime :=
  ⟨F.residueCharacteristic_prime⟩

/-- The residue characteristic vanishes after reduction modulo the maximal
ideal.  This is the first characteristic input in the converse direction of
the local-field structure theory, the local-field structure classification. -/
theorem residueCharacteristic_natCast_residue_eq_zero
    (F : LocalField.{u, v} K) :
    F.residueMap (F.residueCharacteristic : F.valuationSubring) = 0 := by
  calc
    F.residueMap (F.residueCharacteristic : F.valuationSubring)
        = (F.residueCharacteristic : F.residueField) := by
          exact map_natCast F.residueMap F.residueCharacteristic
    _ = 0 := by
      exact ringChar.Nat.cast_ringChar (R := F.residueField)

/-- The residue characteristic belongs to the maximal ideal of the valuation
ring. -/
theorem residueCharacteristic_natCast_mem_maximalIdeal
    (F : LocalField.{u, v} K) :
    (F.residueCharacteristic : F.valuationSubring) ∈ F.maximalIdeal :=
  (F.toCompleteDVF.residue_eq_zero_iff
    (F.residueCharacteristic : F.valuationSubring)).1
    F.residueCharacteristic_natCast_residue_eq_zero

/-- Valuatively, the residue characteristic lies in the open unit ball. -/
theorem valuation_residueCharacteristic_natCast_lt_one
    (F : LocalField.{u, v} K) :
    F.toCompleteDVF.valuation
      ((F.residueCharacteristic : F.valuationSubring) : K) < 1 :=
  (F.toCompleteDVF.mem_maximalIdeal_iff
    (F.residueCharacteristic : F.valuationSubring)).1
    F.residueCharacteristic_natCast_mem_maximalIdeal

/-- Field-level form of the previous valuation estimate. -/
theorem valuation_natCast_residueCharacteristic_lt_one
    (F : LocalField.{u, v} K) :
    F.toCompleteDVF.valuation (F.residueCharacteristic : K) < 1 := by
  have hcast :
      ((F.residueCharacteristic : F.valuationSubring) : K) =
        (F.residueCharacteristic : K) := by
    exact map_natCast F.toCompleteDVF.valuation.valuationSubring.subtype
      F.residueCharacteristic
  rw [← hcast]
  exact F.valuation_residueCharacteristic_natCast_lt_one

/-- In mixed characteristic, the residue characteristic is a nonzero element of
the field even though it reduces to zero. -/
theorem natCast_residueCharacteristic_ne_zero_of_charZero
    (F : LocalField.{u, v} K) [CharZero K] :
    (F.residueCharacteristic : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr F.residueCharacteristic_ne_zero

/-- For an arbitrary integer, membership in the maximal ideal is exactly
divisibility by the residue characteristic. -/
theorem intCast_mem_maximalIdeal_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    (z : F.valuationSubring) ∈ F.maximalIdeal ↔
      (F.residueCharacteristic : ℤ) ∣ z := by
  rw [← F.toCompleteDVF.residue_eq_zero_iff (z : F.valuationSubring)]
  rw [map_intCast]
  exact
    CharP.intCast_eq_zero_iff
      (R := F.residueField) F.residueCharacteristic z

/-- Natural-number version of
`intCast_mem_maximalIdeal_iff_residueCharacteristic_dvd`. -/
theorem natCast_mem_maximalIdeal_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    (n : F.valuationSubring) ∈ F.maximalIdeal ↔
      F.residueCharacteristic ∣ n := by
  rw [← F.toCompleteDVF.residue_eq_zero_iff (n : F.valuationSubring)]
  rw [map_natCast]
  exact ringChar.spec (R := F.residueField) n

/-- Integer-valued maximal-ideal membership as a valuation inequality. -/
theorem valuationSubring_intCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) < 1 ↔
      (F.residueCharacteristic : ℤ) ∣ z :=
  (F.toCompleteDVF.mem_maximalIdeal_iff
    (z : F.valuationSubring)).symm.trans
    (F.intCast_mem_maximalIdeal_iff_residueCharacteristic_dvd z)

/-- Natural-number-valued maximal-ideal membership as a valuation inequality. -/
theorem valuationSubring_natCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) < 1 ↔
      F.residueCharacteristic ∣ n :=
  (F.toCompleteDVF.mem_maximalIdeal_iff
    (n : F.valuationSubring)).symm.trans
    (F.natCast_mem_maximalIdeal_iff_residueCharacteristic_dvd n)

/-- An integer prime to the residue characteristic is a unit in the valuation
ring. -/
theorem isUnit_intCast_iff_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    IsUnit (z : F.valuationSubring) ↔
      ¬ (F.residueCharacteristic : ℤ) ∣ z := by
  rw [← F.toCompleteDVF.residue_ne_zero_iff_isUnit (z : F.valuationSubring)]
  rw [map_intCast]
  exact
    not_congr
      (CharP.intCast_eq_zero_iff
        (R := F.residueField) F.residueCharacteristic z)

/-- A natural number prime to the residue characteristic is a unit in the
valuation ring. -/
theorem isUnit_natCast_iff_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUnit (n : F.valuationSubring) ↔
      ¬ F.residueCharacteristic ∣ n := by
  rw [← F.toCompleteDVF.residue_ne_zero_iff_isUnit (n : F.valuationSubring)]
  rw [map_natCast]
  exact not_congr (ringChar.spec (R := F.residueField) n)

/-- An integer prime to the residue characteristic has valuation one. -/
theorem valuationSubring_intCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {z : ℤ}
    (hz : ¬ (F.residueCharacteristic : ℤ) ∣ z) :
    F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) = 1 := by
  have hle :
      F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) ≤ 1 :=
    (F.toCompleteDVF.mem_valuationSubring_iff
      ((z : F.valuationSubring) : K)).1
      (z : F.valuationSubring).property
  have hnlt :
      ¬ F.toCompleteDVF.valuation ((z : F.valuationSubring) : K) < 1 := by
    intro hlt
    exact hz
      ((F.valuationSubring_intCast_lt_one_iff_residueCharacteristic_dvd z).1 hlt)
  exact le_antisymm hle (le_of_not_gt hnlt)

/-- A natural number prime to the residue characteristic has valuation one. -/
theorem valuationSubring_natCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {n : ℕ}
    (hn : ¬ F.residueCharacteristic ∣ n) :
    F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) = 1 := by
  have hle :
      F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) ≤ 1 :=
    (F.toCompleteDVF.mem_valuationSubring_iff
      ((n : F.valuationSubring) : K)).1
      (n : F.valuationSubring).property
  have hnlt :
      ¬ F.toCompleteDVF.valuation ((n : F.valuationSubring) : K) < 1 := by
    intro hlt
    exact hn
      ((F.valuationSubring_natCast_lt_one_iff_residueCharacteristic_dvd n).1 hlt)
  exact le_antisymm hle (le_of_not_gt hnlt)

/-- Field-level integer valuation criterion for the residue characteristic. -/
theorem valuation_intCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (z : ℤ) :
    F.toCompleteDVF.valuation (z : K) < 1 ↔
      (F.residueCharacteristic : ℤ) ∣ z := by
  have hcast :
      ((z : F.valuationSubring) : K) = (z : K) := by
    exact map_intCast F.toCompleteDVF.valuation.valuationSubring.subtype z
  rw [← hcast]
  exact F.valuationSubring_intCast_lt_one_iff_residueCharacteristic_dvd z

/-- Field-level natural-number valuation criterion for the residue
characteristic. -/
theorem valuation_natCast_lt_one_iff_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) (n : ℕ) :
    F.toCompleteDVF.valuation (n : K) < 1 ↔
      F.residueCharacteristic ∣ n := by
  have hcast :
      ((n : F.valuationSubring) : K) = (n : K) := by
    exact map_natCast F.toCompleteDVF.valuation.valuationSubring.subtype n
  rw [← hcast]
  exact F.valuationSubring_natCast_lt_one_iff_residueCharacteristic_dvd n

/-- Field-level integer valuation-one criterion away from the residue
characteristic. -/
theorem valuation_intCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {z : ℤ}
    (hz : ¬ (F.residueCharacteristic : ℤ) ∣ z) :
    F.toCompleteDVF.valuation (z : K) = 1 := by
  have hcast :
      ((z : F.valuationSubring) : K) = (z : K) := by
    exact map_intCast F.toCompleteDVF.valuation.valuationSubring.subtype z
  rw [← hcast]
  exact F.valuationSubring_intCast_eq_one_of_not_residueCharacteristic_dvd hz

/-- Field-level natural-number valuation-one criterion away from the residue
characteristic. -/
theorem valuation_natCast_eq_one_of_not_residueCharacteristic_dvd
    (F : LocalField.{u, v} K) {n : ℕ}
    (hn : ¬ F.residueCharacteristic ∣ n) :
    F.toCompleteDVF.valuation (n : K) = 1 := by
  have hcast :
      ((n : F.valuationSubring) : K) = (n : K) := by
    exact map_natCast F.toCompleteDVF.valuation.valuationSubring.subtype n
  rw [← hcast]
  exact F.valuationSubring_natCast_eq_one_of_not_residueCharacteristic_dvd hn

/-- Every integer lies in the valuation subring.  This is the denominator
control input for the mixed-characteristic branch of the local-field structure classification. -/
theorem valuation_intCast_le_one (F : LocalField.{u, v} K) (z : ℤ) :
    F.toCompleteDVF.valuation (z : K) ≤ 1 := by
  have hmem :
      ((z : F.valuationSubring) : K) ∈
        F.toCompleteDVF.valuation.valuationSubring :=
    (z : F.valuationSubring).property
  have hcast :
      ((z : F.valuationSubring) : K) = (z : K) := by
    exact map_intCast F.toCompleteDVF.valuation.valuationSubring.subtype z
  rw [← hcast]
  exact
    (F.toCompleteDVF.mem_valuationSubring_iff
      ((z : F.valuationSubring) : K)).1 hmem

/-- Every natural number lies in the valuation subring. -/
theorem valuation_natCast_le_one (F : LocalField.{u, v} K) (n : ℕ) :
    F.toCompleteDVF.valuation (n : K) ≤ 1 := by
  simpa using F.valuation_intCast_le_one (n : ℤ)

/-- If the denominator of a rational number is prime to the residue
characteristic, then its valuation is the valuation of its numerator. -/
theorem valuation_ratCast_eq_intCast_of_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : ¬ F.residueCharacteristic ∣ q.den) :
    F.toCompleteDVF.valuation (q : K) =
      F.toCompleteDVF.valuation (q.num : K) := by
  calc
    F.toCompleteDVF.valuation (q : K)
        = F.toCompleteDVF.valuation ((q.num : K) / (q.den : K)) := by
          rw [Rat.cast_def]
    _ = F.toCompleteDVF.valuation (q.num : K) /
        F.toCompleteDVF.valuation (q.den : K) := by
          exact F.toCompleteDVF.valuation.map_div (q.num : K) (q.den : K)
    _ = F.toCompleteDVF.valuation (q.num : K) / 1 := by
          rw [F.valuation_natCast_eq_one_of_not_residueCharacteristic_dvd hden]
    _ = F.toCompleteDVF.valuation (q.num : K) := by
          simp

/-- A rational number with denominator prime to the residue characteristic lies
in the valuation subring.  This is the local `ℤ_(p)` input for the converse
classification in the local-field structure theory, the local-field structure classification. -/
theorem valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : ¬ F.residueCharacteristic ∣ q.den) :
    F.toCompleteDVF.valuation (q : K) ≤ 1 := by
  rw [F.valuation_ratCast_eq_intCast_of_not_residueCharacteristic_dvd_den q hden]
  exact F.valuation_intCast_le_one q.num

/-- Valuation-subring membership form of
`valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den`. -/
theorem ratCast_mem_valuationSubring_of_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : ¬ F.residueCharacteristic ∣ q.den) :
    (q : K) ∈ F.toCompleteDVF.valuation.valuationSubring :=
  (F.toCompleteDVF.mem_valuationSubring_iff (q : K)).2
    (F.valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den q hden)

/-- In a reduced rational number, if the denominator is divisible by the
residue characteristic then the numerator is not. -/
theorem not_residueCharacteristic_dvd_rat_num_of_dvd_den
    (F : LocalField.{u, v} K) (q : ℚ)
    (hden : F.residueCharacteristic ∣ q.den) :
    ¬ (F.residueCharacteristic : ℤ) ∣ q.num := by
  intro hnum
  have hnumNat : F.residueCharacteristic ∣ q.num.natAbs :=
    (Int.natCast_dvd.mp hnum)
  have hp_one : F.residueCharacteristic = 1 :=
    Nat.eq_one_of_dvd_coprimes q.reduced hnumNat hden
  exact F.residueCharacteristic_prime.ne_one hp_one

/-- For mixed-characteristic local fields, the rational numbers lying in the
valuation subring are exactly those whose denominator is prime to the residue
characteristic. -/
theorem valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    F.toCompleteDVF.valuation (q : K) ≤ 1 ↔
      ¬ F.residueCharacteristic ∣ q.den := by
  constructor
  · intro hle hden
    have hnumNot :
        ¬ (F.residueCharacteristic : ℤ) ∣ q.num :=
      F.not_residueCharacteristic_dvd_rat_num_of_dvd_den q hden
    have hnumVal :
        F.toCompleteDVF.valuation (q.num : K) = 1 :=
      F.valuation_intCast_eq_one_of_not_residueCharacteristic_dvd hnumNot
    have hdenValLt :
        F.toCompleteDVF.valuation (q.den : K) < 1 :=
      (F.valuation_natCast_lt_one_iff_residueCharacteristic_dvd q.den).2 hden
    have hdenNe : (q.den : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr q.den_ne_zero
    have hdenValPos :
        0 < F.toCompleteDVF.valuation (q.den : K) :=
      F.toCompleteDVF.valuation.pos_iff.2 hdenNe
    have hqVal :
        F.toCompleteDVF.valuation (q : K) =
          F.toCompleteDVF.valuation (q.num : K) /
            F.toCompleteDVF.valuation (q.den : K) := by
      calc
        F.toCompleteDVF.valuation (q : K)
            = F.toCompleteDVF.valuation ((q.num : K) / (q.den : K)) := by
              rw [Rat.cast_def]
        _ = F.toCompleteDVF.valuation (q.num : K) /
            F.toCompleteDVF.valuation (q.den : K) := by
              exact F.toCompleteDVF.valuation.map_div (q.num : K) (q.den : K)
    have hgt : 1 < F.toCompleteDVF.valuation (q : K) := by
      rw [hqVal, hnumVal]
      simpa [one_div] using (one_lt_inv₀ hdenValPos).2 hdenValLt
    exact (not_lt_of_ge hle) hgt
  · exact F.valuation_ratCast_le_one_of_not_residueCharacteristic_dvd_den q

/-- Valuation-subring membership version of
`valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den`. -/
theorem ratCast_mem_valuationSubring_iff_not_residueCharacteristic_dvd_den
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    (q : K) ∈ F.toCompleteDVF.valuation.valuationSubring ↔
      ¬ F.residueCharacteristic ∣ q.den :=
  (F.toCompleteDVF.mem_valuationSubring_iff (q : K)).trans
    (F.valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den q)

/-- The restriction of the local-field valuation to `ℚ` has the same valuation
subring as the `p`-adic valuation, where `p` is the residue characteristic. -/
theorem valuation_ratCast_le_one_iff_padicValuation_le_one
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    F.toCompleteDVF.valuation (q : K) ≤ 1 ↔
      Rat.padicValuation F.residueCharacteristic q ≤ 1 :=
  (F.valuation_ratCast_le_one_iff_not_residueCharacteristic_dvd_den q).trans
    (Rat.padicValuation_le_one_iff
      (p := F.residueCharacteristic) (x := q)).symm

/-- Valuation-subring membership version of
`valuation_ratCast_le_one_iff_padicValuation_le_one`. -/
theorem ratCast_mem_valuationSubring_iff_padicValuation_le_one
    (F : LocalField.{u, v} K) [CharZero K] (q : ℚ) :
    (q : K) ∈ F.toCompleteDVF.valuation.valuationSubring ↔
      Rat.padicValuation F.residueCharacteristic q ≤ 1 :=
  (F.toCompleteDVF.mem_valuationSubring_iff (q : K)).trans
    (F.valuation_ratCast_le_one_iff_padicValuation_le_one q)

/-- The valuation subring pulled back from `K` along the rational embedding is
the usual `p`-adic valuation subring of `ℚ`. -/
theorem ratCast_preimage_valuationSubring_eq_padicValuationSubring
    (F : LocalField.{u, v} K) [CharZero K] :
    F.toCompleteDVF.valuation.valuationSubring.comap (Rat.castHom K) =
      (Rat.padicValuation F.residueCharacteristic).valuationSubring := by
  ext q
  rw [ValuationSubring.mem_comap]
  simpa using F.ratCast_mem_valuationSubring_iff_padicValuation_le_one q

/-- The valuation on `K`, restricted along `ℚ → K`, is equivalent to the
`p`-adic valuation on `ℚ`. -/
theorem ratCast_valuation_isEquiv_padicValuation
    (F : LocalField.{u, v} K) [CharZero K] :
    (F.toCompleteDVF.valuation.comap (Rat.castHom K)).IsEquiv
      (Rat.padicValuation F.residueCharacteristic) := by
  refine (Valuation.isEquiv_iff_valuationSubring
    (v₁ := F.toCompleteDVF.valuation.comap (Rat.castHom K))
    (v₂ := Rat.padicValuation F.residueCharacteristic)).2 ?_
  ext q
  change F.toCompleteDVF.valuation ((Rat.castHom K) q) ≤ 1 ↔
    Rat.padicValuation F.residueCharacteristic q ≤ 1
  simpa using F.valuation_ratCast_le_one_iff_padicValuation_le_one q

/-- In positive equal characteristic, the residue field has the same
characteristic as the local field. -/
theorem residueField_charP_of_charP
    (F : LocalField.{u, v} K) (p : ℕ) [CharP K p] (hp : p ≠ 0) :
    CharP F.residueField p := by
  exact CharP.of_ringHom_of_ne_zero F.residueMap p hp

/-- In positive equal characteristic, the residue characteristic is the
characteristic of the local field. -/
theorem residueCharacteristic_eq_of_charP
    (F : LocalField.{u, v} K) (p : ℕ) [CharP K p] (hp : p ≠ 0) :
    F.residueCharacteristic = p := by
  have : CharP F.residueField p :=
    F.residueField_charP_of_charP p hp
  exact ringChar.eq F.residueField p

/-- Any finite residue-field algebra over a local field residue field is
algebraic. -/
theorem residueExtension_isAlgebraic_of_finite
    (F : LocalField.{u, v} K) {k : Type w} [Field k]
    [Algebra F.residueField k] [Finite k] :
    Algebra.IsAlgebraic F.residueField k := by
  let : Module.Finite F.residueField k :=
    Module.Finite.of_finite
  exact Algebra.IsAlgebraic.of_finite F.residueField k

/-- Any finite residue-field algebra over a local field residue field is
separable. -/
theorem residueExtension_isSeparable_of_finite
    (F : LocalField.{u, v} K) {k : Type w} [Field k]
    [Algebra F.residueField k] [Finite k] :
    Algebra.IsSeparable F.residueField k := by
  let : Module.Finite F.residueField k :=
    Module.Finite.of_finite
  let : Algebra.IsAlgebraic F.residueField k :=
    Algebra.IsAlgebraic.of_finite F.residueField k
  infer_instance

/-- The residue-field algebra between two local-field packages is separable. -/
theorem residueExtension_isSeparable
    (F : LocalField.{u, v} K) {L : Type w} [Field L]
    (E : LocalField.{w, x} L) [Algebra F.residueField E.residueField] :
    Algebra.IsSeparable F.residueField E.residueField :=
  F.residueExtension_isSeparable_of_finite (k := E.residueField)

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.CyclicValueGroup
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Cyclic value groups and normalized uniformizers

This file supplies the ordered-group and rank-one facts used for actual
multiplicative valuation ranges, together with normalized uniformizer results
for `ℤᵐ⁰`-valued valuations.
-/

noncomputable section

universe u x

open WithZero
open scoped NNReal Valued WithZero

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace WithZeroValuation

variable {R : Type u}
variable {Gamma : Type x} [LinearOrderedCommGroupWithZero Gamma]

/-- A nontrivial `ℤᵐ⁰`-valued valuation is rank one via the standard strictly
monotone embedding `ℤᵐ⁰ -> ℝ≥0`.  This is kept as an explicit definition, not
a global instance, so later finite-dimensional closedness arguments can opt in
without changing typeclass search everywhere. -/
@[implicit_reducible]
noncomputable def rankOne
    [Ring R]
    (v : _root_.Valuation R ℤᵐ⁰) [v.IsNontrivial] : v.RankOne where
  hom' :=
    (WithZeroMulInt.toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)).comp
      MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' :=
    (WithZeroMulInt.toNNReal_strictMono
      (by norm_num : (1 : ℝ≥0) < 2)).comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial :=
    _root_.Valuation.IsNontrivial.exists_val_nontrivial (v := v)

/-- A cyclic linearly ordered commutative group is multiplicatively
Archimedean.  Mathlib supplies the valuation-theoretic equivalence
`RankOne <-> MulArchimedean`; this lemma supplies the missing ordered-group
input for actual valuation ranges whose unit group has already been proved
cyclic. -/
theorem isCyclic_mulArchimedean
    (G : Type*) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [IsCyclic G] :
    MulArchimedean G := by
  classical
  by_cases hsub : Subsingleton G
  · refine ⟨fun _ y hy => ?_⟩
    exact (hy.ne' (Subsingleton.elim y 1)).elim
  have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
  let a : G := LinearOrderedCommGroup.Subgroup.genLTOne (⊤ : Subgroup G)
  let b : G := a⁻¹
  have hb : 1 < b := by
    have ha : a < 1 := by
      simpa [a] using
      LinearOrderedCommGroup.Subgroup.genLTOne_lt_one (⊤ : Subgroup G)
    simpa [b] using (one_lt_inv'.2 ha)
  have hbtop : Subgroup.zpowers b = (⊤ : Subgroup G) := by
    have hatop : Subgroup.zpowers a = (⊤ : Subgroup G) := by
      simp [a]
    simpa [b, Subgroup.zpowers_inv] using hatop
  refine ⟨fun x y hy => ?_⟩
  have hxmem : x ∈ Subgroup.zpowers b := by
    rw [hbtop]
    trivial
  have hymem : y ∈ Subgroup.zpowers b := by
    rw [hbtop]
    trivial
  rw [Subgroup.mem_zpowers_iff] at hxmem hymem
  rcases hxmem with ⟨m, rfl⟩
  rcases hymem with ⟨l, hy_eq⟩
  rw [← hy_eq] at hy
  have hlpos : 0 < l :=
    (zpow_lt_zpow_iff_right hb).1 (by simpa using hy)
  obtain ⟨n, hn⟩ := Archimedean.arch m hlpos
  refine ⟨n, ?_⟩
  rw [← hy_eq]
  have hmn : m ≤ l * (n : ℤ) := by
    simpa [nsmul_eq_mul, mul_comm] using hn
  calc
    b ^ m ≤ b ^ (l * (n : ℤ)) :=
      (zpow_le_zpow_iff_right hb).2 hmn
    _ = (b ^ l) ^ n := by
      rw [zpow_mul, zpow_natCast]

/-- If the nonzero part of a value group is cyclic, the value group is
multiplicatively Archimedean. -/
theorem units_isCyclic_mulArchimedean
    (Gamma : Type x) [LinearOrderedCommGroupWithZero Gamma]
    [IsCyclic Gammaˣ] :
    MulArchimedean Gamma := by
  have : MulArchimedean Gammaˣ :=
    isCyclic_mulArchimedean Gammaˣ
  exact (Units.mulArchimedean_iff (G₀ := Gamma)).1 inferInstance

/-- A nontrivial valuation whose ambient value group has cyclic unit group is
rank one.  This is used only after restricting an abstract complete-DVF
valuation to its actual range. -/
@[implicit_reducible]
noncomputable def rankOneOfUnitsIsCyclic
    [Ring R]
    (v : _root_.Valuation R Gamma) [v.IsNontrivial] [IsCyclic Gammaˣ] :
    v.RankOne := by
  haveI : MulArchimedean Gamma :=
    units_isCyclic_mulArchimedean Gamma
  haveI :
      MulArchimedean
        v.ValueGroup₀ :=
    MulArchimedean.comap
      (MonoidWithZeroHom.ValueGroup₀.embedding
        (f := (v : R →*₀ Gamma))).toMonoidHom
      (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (v : R →*₀ Gamma)))
  exact
    Classical.choice
      ((_root_.Valuation.nonempty_rankOne_iff_mulArchimedean
        (v := v)).2 inferInstance)

open LinearOrderedCommGroup

/-- For a valuation with values in the standard group `ℤᵐ⁰`, an element of
value `exp (-1)` is a uniformizer. -/
theorem isUniformizer_of_valuation_eq_exp_neg_one
    {K : Type u} [Field K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [v.IsRankOneDiscrete] (π : K)
    (hπ : v π = WithZero.exp (-1 : ℤ)) :
    v.IsUniformizer π := by
  rw [_root_.Valuation.IsUniformizer.iff, hπ]
  simpa using
    (congrArg Units.val
      (_root_.Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range
        (v := v) ⟨π, hπ⟩)).symm

/-- A surjective standard `ℤᵐ⁰`-valued valuation has a normalized
uniformizer in its valuation subring. -/
theorem exists_valuationSubring_valuation_eq_exp_neg_one_of_surjective
    {K : Type u} [Field K]
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    (hv : Function.Surjective v) :
    ∃ π : v.valuationSubring,
      v (π : K) = WithZero.exp (-1 : ℤ) := by
  rcases hv (WithZero.exp (-1 : ℤ)) with ⟨π, hπ⟩
  have hπmem : π ∈ v.valuationSubring := by
    change v π ≤ 1
    rw [hπ]
    change WithZero.exp (-1 : ℤ) ≤ WithZero.exp (0 : ℤ)
    rw [WithZero.exp_le_exp]
    norm_num
  exact ⟨⟨π, hπmem⟩, hπ⟩


end WithZeroValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.RangeRestriction
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Restricting a valuation to its multiplicative range

The restricted valuation has the same valuation ring, maximal ideal, and
residue field as the original valuation.
-/

noncomputable section

universe u x

open WithZero
open scoped NNReal Valued WithZero

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace WithZeroValuation

variable {R : Type u}
variable {Gamma : Type x} [LinearOrderedCommGroupWithZero Gamma]

section Field

variable [Field R]

/-- Restrict a valuation's codomain to its actual multiplicative range.

This removes irrelevant ambient value-group elements.  It is the value-group
normalization needed before finite-dimensional closedness can be used for an
abstract chosen local-field valuation. -/
def mrangeRestrict (v : _root_.Valuation R Gamma) :
    _root_.Valuation R (MonoidHom.mrange v.toMonoidWithZeroHom) where
  toFun r := ⟨v r, ⟨r, rfl⟩⟩
  map_one' := by
    ext
    exact map_one v
  map_zero' := by
    ext
    exact map_zero v
  map_mul' x y := by
    ext
    exact map_mul v x y
  map_add_le_max' x y := by
    rw [← Subtype.coe_le_coe]
    exact map_add_le_max v x y

/-- The defining evaluation formula for `mrangeRestrict` is `(mrangeRestrict v x : Gamma) = v x`. -/
@[simp]
theorem mrangeRestrict_apply (v : _root_.Valuation R Gamma) (x : R) :
    (mrangeRestrict v x : Gamma) = v x :=
  rfl

/-- Passing to the actual multiplicative range does not change the valuation
subring predicate. -/
theorem mem_mrangeRestrict_valuationSubring_iff
    (v : _root_.Valuation R Gamma) (x : R) :
    x ∈ (mrangeRestrict v).valuationSubring ↔ x ∈ v.valuationSubring := by
  rw [_root_.Valuation.mem_valuationSubring_iff,
    _root_.Valuation.mem_valuationSubring_iff]
  rw [← Subtype.coe_le_coe]
  rfl

/-- The valuation subring is unchanged after restricting the value group to
the actual multiplicative range. -/
noncomputable def valuationSubringEquivMrangeRestrict
    (v : _root_.Valuation R Gamma) :
    v.valuationSubring ≃+* (mrangeRestrict v).valuationSubring where
  toFun x :=
    ⟨x, (mem_mrangeRestrict_valuationSubring_iff v x).2 x.2⟩
  invFun x :=
    ⟨x, (mem_mrangeRestrict_valuationSubring_iff v x).1 x.2⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl
  map_mul' x y := by ext; rfl
  map_add' x y := by ext; rfl

/--
Establishes the identity `((valuationSubringEquivMrangeRestrict v x : (mrangeRestrict
v).valuationSubring) : R) = x`.
-/
@[simp]
theorem valuationSubringEquivMrangeRestrict_apply_coe
    (v : _root_.Valuation R Gamma) (x : v.valuationSubring) :
    ((valuationSubringEquivMrangeRestrict v x :
      (mrangeRestrict v).valuationSubring) : R) = x :=
  rfl

variable {K : Type u} [Field K]

/-- The valuation-subring equivalence induced by range restriction preserves
the maximal ideal. -/
theorem valuationSubringEquivMrangeRestrict_mem_maximalIdeal_iff
    (v : _root_.Valuation K Gamma) (x : v.valuationSubring) :
    valuationSubringEquivMrangeRestrict v x ∈
        IsLocalRing.maximalIdeal (mrangeRestrict v).valuationSubring ↔
      x ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
  rw [_root_.Valuation.mem_maximalIdeal_iff,
    _root_.Valuation.mem_maximalIdeal_iff]
  rw [← Subtype.coe_lt_coe]
  rfl

/--
Establishes the identity `(IsLocalRing.maximalIdeal v.valuationSubring).map
(valuationSubringEquivMrangeRestrict v : v.valuationSubring →+* (mrangeRestrict
v).valuationSubring) = IsLocalRing.maximalIdeal (mrangeRestrict v).valuationSubring`.
-/
@[simp]
theorem valuationSubringEquivMrangeRestrict_map_maximalIdeal
    (v : _root_.Valuation K Gamma) :
    (IsLocalRing.maximalIdeal v.valuationSubring).map
        (valuationSubringEquivMrangeRestrict v :
          v.valuationSubring →+* (mrangeRestrict v).valuationSubring) =
      IsLocalRing.maximalIdeal (mrangeRestrict v).valuationSubring := by
  let e := valuationSubringEquivMrangeRestrict v
  ext y
  rw [Ideal.mem_map_iff_of_surjective
    (e : v.valuationSubring →+* (mrangeRestrict v).valuationSubring)
    e.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (valuationSubringEquivMrangeRestrict_mem_maximalIdeal_iff v x).2 hx
  · intro hy
    refine ⟨e.symm y, ?_, by simp [e]⟩
    exact
      (valuationSubringEquivMrangeRestrict_mem_maximalIdeal_iff v (e.symm y)).1
        (by simpa [e] using hy)

/-- Restricting a valuation to its actual multiplicative range induces the
same residue field. -/
noncomputable def residueFieldEquivMrangeRestrict
    (v : _root_.Valuation K Gamma) :
    IsLocalRing.ResidueField v.valuationSubring ≃+*
      IsLocalRing.ResidueField (mrangeRestrict v).valuationSubring := by
  let e := valuationSubringEquivMrangeRestrict v
  letI : IsLocalHom
      (e : v.valuationSubring →+* (mrangeRestrict v).valuationSubring) :=
    IsLocalHom.of_surjective
      (e : v.valuationSubring →+* (mrangeRestrict v).valuationSubring)
      e.surjective
  exact IsLocalRing.ResidueField.mapEquiv e

end Field

end WithZeroValuation
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.ValuationSubringUnits.ValuationSubringUnitMap
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Valuation-subring units inside field units

This file defines the canonical homomorphism from units of a complete-DVF
valuation ring to units of its fraction field.
-/

noncomputable section

universe u v

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField

namespace CompleteDVF

variable {K : Type u} [Field K]

/-- The inclusion `O_K^* -> K^*` for the chosen valuation ring of a complete
DVF. -/
noncomputable def valuationSubringUnitsToFieldUnits
    (F : CompleteDVF.{u, v} K) : F.valuationSubringˣ →* Kˣ :=
  F.valuation.valuationSubring.unitGroup.subtype.comp
    F.valuation.valuationSubring.unitGroupMulEquiv.symm.toMonoidHom

/--
The defining evaluation formula for `coe_valuationSubringUnitsToFieldUnits` is
`(((CompleteDVF.valuationSubringUnitsToFieldUnits F) a : Kˣ) : K) = (a : F.valuationSubring)`.
-/
@[simp] theorem coe_valuationSubringUnitsToFieldUnits_apply
    (F : CompleteDVF.{u, v} K) (a : F.valuationSubringˣ) :
    (((LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F) a : Kˣ) : K) =
      (a : F.valuationSubring) := by
  change
    ((F.valuation.valuationSubring.unitGroupMulEquiv.symm a : Kˣ) : K) =
      (a : K)
  exact _root_.ValuationSubring.coe_unitGroupMulEquiv_symm_apply
    (A := F.valuation.valuationSubring) (K := K) a

/--
Establishes the membership statement `(CompleteDVF.valuationSubringUnitsToFieldUnits F) a ∈
F.valuation.valuationSubring.unitGroup`.
-/
theorem valuationSubringUnitsToFieldUnits_mem_unitGroup
    (F : CompleteDVF.{u, v} K) (a : F.valuationSubringˣ) :
    (LocalFieldTheory.DiscreteValuationField.CompleteDVF.valuationSubringUnitsToFieldUnits F) a ∈
      F.valuation.valuationSubring.unitGroup := by
  change
    ((F.valuation.valuationSubring.unitGroupMulEquiv.symm a :
      F.valuation.valuationSubring.unitGroup) : Kˣ) ∈
      F.valuation.valuationSubring.unitGroup
  exact (F.valuation.valuationSubring.unitGroupMulEquiv.symm a).2


end CompleteDVF
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.Analytic.DenominatorValuation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Valuations of natural-number denominators

For a complete discrete valuation with value group `WithZero (Multiplicative ℤ)`
and finite residue field, this file constructs the ramification index
`e = v_K(p)` from the valuation itself.  In mixed characteristic it then proves
the natural-number valuation formula used in the logarithm and exponential theorems.
-/

noncomputable section

universe u

namespace LocalFieldTheory.DiscreteValuationField
namespace LocalField

variable {K : Type u} [Field K]

/-- The full ordered group structure whose ordered-monoid parent is the
canonical one used by `Valuation` on `ℤᵐ⁰`. -/
@[reducible] def coherentWithZeroMultiplicativeIntGroup :
    LinearOrderedCommGroupWithZero
      (WithZero (Multiplicative ℤ)) where
  __ :=
    (inferInstance :
      LinearOrderedCommMonoidWithZero
        (WithZero (Multiplicative ℤ)))
  __ :=
    (inferInstance :
      CommGroupWithZero
        (WithZero (Multiplicative ℤ)))

/-- Package a standard `ℤᵐ⁰`-valued complete discrete valuation with finite
residue field as a local field. -/
def ofWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] :
    LocalField.{u, 0} K where
  toCompleteDVF :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      instValueGroup := coherentWithZeroMultiplicativeIntGroup
      valuation := v
      instCompleteDiscrete := inferInstance }
  residueFinite := by
    change Finite (IsLocalRing.ResidueField v.valuationSubring)
    infer_instance

/-- The ramification index `e = v_K(p)` of a standard mixed-characteristic
local field, obtained from the exponent of the value of its residue
characteristic `p`. -/
def ramificationIndexOfWithZeroValuation
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] : ℕ :=
  Int.toNat
    (-WithZero.log
      (v ((ofWithZeroValuation v).residueCharacteristic : K)))

/-- The natural ramification index recovers the normalized integer valuation
of the residue characteristic. -/
theorem ramificationIndexOfWithZeroValuation_intCast
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    (ramificationIndexOfWithZeroValuation v : ℤ) =
      -WithZero.log
        (v ((ofWithZeroValuation v).residueCharacteristic : K)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpK : (F.residueCharacteristic : K) ≠ 0 :=
    F.natCast_residueCharacteristic_ne_zero_of_charZero
  have hpv_ne : v (F.residueCharacteristic : K) ≠ 0 :=
    (_root_.Valuation.ne_zero_iff v).2 hpK
  have hpv_lt :
      v (F.residueCharacteristic : K) <
        (1 : WithZero (Multiplicative ℤ)) := by
    exact F.valuation_natCast_residueCharacteristic_lt_one
  have hlogneg :
      WithZero.log (v (F.residueCharacteristic : K)) < (0 : ℤ) := by
    have hloglt :
        WithZero.log (v (F.residueCharacteristic : K)) <
          WithZero.log (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.log_lt_log hpv_ne one_ne_zero]
      exact hpv_lt
    simpa using hloglt
  have hnonneg :
      0 ≤ -WithZero.log (v (F.residueCharacteristic : K)) :=
    (neg_pos.mpr hlogneg).le
  simpa [ramificationIndexOfWithZeroValuation, F] using
    Int.toNat_of_nonneg hnonneg

/-- The ramification index of a mixed-characteristic local field is positive. -/
theorem ramificationIndexOfWithZeroValuation_pos
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    0 < ramificationIndexOfWithZeroValuation v := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpK : (F.residueCharacteristic : K) ≠ 0 :=
    F.natCast_residueCharacteristic_ne_zero_of_charZero
  have hpv_ne : v (F.residueCharacteristic : K) ≠ 0 :=
    (_root_.Valuation.ne_zero_iff v).2 hpK
  have hpv_lt :
      v (F.residueCharacteristic : K) <
        (1 : WithZero (Multiplicative ℤ)) := by
    exact F.valuation_natCast_residueCharacteristic_lt_one
  have hlogneg :
      WithZero.log (v (F.residueCharacteristic : K)) < (0 : ℤ) := by
    have hloglt :
        WithZero.log (v (F.residueCharacteristic : K)) <
          WithZero.log (1 : WithZero (Multiplicative ℤ)) := by
      rw [WithZero.log_lt_log hpv_ne one_ne_zero]
      exact hpv_lt
    simpa using hloglt
  have heInt :
      (0 : ℤ) < (ramificationIndexOfWithZeroValuation v : ℤ) := by
    rw [ramificationIndexOfWithZeroValuation_intCast v]
    exact neg_pos.mpr hlogneg
  exact_mod_cast heInt

/-- The value of the residue characteristic is `exp (-e)`, where `e` is the
ramification index constructed from the valuation. -/
theorem valuation_residueCharacteristic_eq_exp_neg_ramificationIndex
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K] :
    v ((ofWithZeroValuation v).residueCharacteristic : K) =
      WithZero.exp (-(ramificationIndexOfWithZeroValuation v : ℤ)) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  have hpK : (F.residueCharacteristic : K) ≠ 0 :=
    F.natCast_residueCharacteristic_ne_zero_of_charZero
  have hpv_ne : v (F.residueCharacteristic : K) ≠ 0 :=
    (_root_.Valuation.ne_zero_iff v).2 hpK
  have hpv_ne' :
      v ((ofWithZeroValuation v).residueCharacteristic : K) ≠ 0 := by
    simpa [F] using hpv_ne
  calc
    v ((ofWithZeroValuation v).residueCharacteristic : K) =
        WithZero.exp
          (WithZero.log
            (v ((ofWithZeroValuation v).residueCharacteristic : K))) :=
      (WithZero.exp_log hpv_ne').symm
    _ = WithZero.exp (-(ramificationIndexOfWithZeroValuation v : ℤ)) := by
      rw [ramificationIndexOfWithZeroValuation_intCast v]
      simp

/-- A nonzero natural number has valuation equal to the value of its
residue-characteristic power.  This is the denominator formula needed for the
logarithm and exponential estimates in the logarithm and exponential estimates. -/
theorem valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (m : ℕ) (hm : m ≠ 0) :
    v (m : K) =
      WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat (ofWithZeroValuation v).residueCharacteristic m : ℤ))) := by
  let F : LocalField.{u, 0} K := ofWithZeroValuation v
  let p : ℕ := F.residueCharacteristic
  let e : ℕ := ramificationIndexOfWithZeroValuation v
  let k : ℕ := padicValNat p m
  let a : ℕ := m / p ^ k
  let : Fact p.Prime := by
    dsimp [p]
    infer_instance
  have hpow : p ^ k ∣ m := by
    simpa only [k, Nat.padicValNat_def] using (pow_multiplicity_dvd p m)
  have hmfac : p ^ k * a = m := by
    exact Nat.mul_div_cancel' hpow
  have ha : ¬ p ∣ a := by
    intro hpa
    have hnot : ¬ p ^ (k + 1) ∣ m := by
      simpa only [k, Nat.padicValNat_def] using
        (pow_succ_multiplicity_not_dvd (p := p) hm)
    apply hnot
    rcases hpa with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    calc
      m = p ^ k * a := hmfac.symm
      _ = p ^ k * (p * b) := by rw [hb]
      _ = p ^ (k + 1) * b := by rw [pow_succ]; ac_rfl
  have hpVal :
      v (p : K) = WithZero.exp (-(e : ℤ)) := by
    simpa [F, p, e] using
      valuation_residueCharacteristic_eq_exp_neg_ramificationIndex v
  have haVal : v (a : K) = 1 := by
    change F.toCompleteDVF.valuation (a : K) = 1
    exact F.valuation_natCast_eq_one_of_not_residueCharacteristic_dvd ha
  have hmK : (m : K) = (p : K) ^ k * (a : K) := by
    exact_mod_cast hmfac.symm
  calc
    v (m : K) = v ((p : K) ^ k * (a : K)) := by rw [hmK]
    _ = v (p : K) ^ k * v (a : K) := by rw [v.map_mul, v.map_pow]
    _ = WithZero.exp (-(e : ℤ)) ^ k := by rw [hpVal, haVal, mul_one]
    _ = WithZero.exp (k • (-(e : ℤ))) := by
      rw [WithZero.exp_nsmul]
    _ = WithZero.exp (-((e : ℤ) * (k : ℤ))) := by
      congr 1
      simp [mul_comm]
    _ = WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat (ofWithZeroValuation v).residueCharacteristic m : ℤ))) := by
      rfl

/-- Successor form of the natural-number valuation formula.  Unlike the main
formula, this needs no explicit nonzero hypothesis. -/
theorem valuation_natCast_succ_eq_exp_neg_ramificationIndex_mul_padicValNat
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (m : ℕ) :
    v ((m + 1 : ℕ) : K) =
      WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat
            (ofWithZeroValuation v).residueCharacteristic (m + 1) : ℤ))) :=
  valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
    v (m + 1) (Nat.succ_ne_zero m)

/-- Factorial form of the natural-number valuation formula, used by the
exponential series in the deep exponential–logarithm equivalence. -/
theorem valuation_natCast_factorial_eq_exp_neg_ramificationIndex_mul_padicValNat
    (v : _root_.Valuation K (WithZero (Multiplicative ℤ)))
    [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
    [Finite (IsLocalRing.ResidueField v.valuationSubring)] [CharZero K]
    (m : ℕ) :
    v ((m.factorial : ℕ) : K) =
      WithZero.exp
        (-((ramificationIndexOfWithZeroValuation v : ℤ) *
          (padicValNat
            (ofWithZeroValuation v).residueCharacteristic m.factorial : ℤ))) :=
  valuation_natCast_eq_exp_neg_ramificationIndex_mul_padicValNat
    v m.factorial (Nat.factorial_ne_zero m)

end LocalField
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationInvariants
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Canonical ramification invariants

The ramification index and residue degree are the ideal-theoretic invariants of
the chosen valuation rings.  Every theorem below is stated directly in the
ambient valued-extension context; there are no compatibility aliases or
extension-marker arguments.
-/

noncomputable section

universe u v w x

namespace LocalFieldTheory.DiscreteValuationField

open ValuationTheory.DiscreteValuationField

namespace ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- The local fundamental identity for a finite extension of valuation rings. -/
theorem degree_eq_ramificationIndex_mul_residueDegree
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF =
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF *
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF :=
  (ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_mul_residueDegree_eq_degree
    base target).symm

/--
Establishes the inequality
`ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF target.toDVF
≠ 0`.
-/
theorem ramificationIndex_ne_zero
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
      base.toDVF target.toDVF ≠ 0 :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_ne_zero
    base target

/--
Establishes the strict bound `0 <
ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF target.toDVF`.
-/
theorem ramificationIndex_pos
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring] :
    0 < ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
      base.toDVF target.toDVF :=
  Nat.pos_of_ne_zero (ramificationIndex_ne_zero base target)

/--
Establishes the inequality `ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
base.toDVF target.toDVF ≠ 0`.
-/
theorem residueDegree_ne_zero
    [Module.Finite base.valuationSubring target.valuationSubring] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
      base.toDVF target.toDVF ≠ 0 :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree_ne_zero
    base target

/--
Establishes the strict bound `0 <
ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF target.toDVF`.
-/
theorem residueDegree_pos
    [Module.Finite base.valuationSubring target.valuationSubring] :
    0 < ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
      base.toDVF target.toDVF :=
  ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree_pos
    base target

/--
Proves the bound `ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
base.toDVF target.toDVF ≤ ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF`.
-/
theorem ramificationIndex_le_degree
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF ≤
      ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF := by
  rw [degree_eq_ramificationIndex_mul_residueDegree base target]
  nth_rw 1 [← mul_one
    (ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
      base.toDVF target.toDVF)]
  exact Nat.mul_le_mul_left _
    (Nat.succ_le_of_lt (residueDegree_pos base target))

/--
Proves the bound `ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF
target.toDVF ≤ ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF`.
-/
theorem residueDegree_le_degree
    [Module.Finite base.valuationSubring target.valuationSubring]
    [Module.IsTorsionFree base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
        base.toDVF target.toDVF ≤
      ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF := by
  rw [degree_eq_ramificationIndex_mul_residueDegree base target]
  calc
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
        base.toDVF target.toDVF ≤
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
            base.toDVF target.toDVF *
          ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
            base.toDVF target.toDVF := by
      nth_rw 1 [← mul_one
        (ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF)]
      exact Nat.mul_le_mul_left _
        (Nat.succ_le_of_lt (ramificationIndex_pos base target))
    _ = _ := Nat.mul_comm _ _

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF = 1` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF target.toDVF
= 1 ∧ ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF target.toDVF
= 1`.
-/
theorem degree_eq_one_iff_ramificationIndex_eq_one_and_residueDegree_eq_one
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.degree
          base.toDVF target.toDVF = 1 ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF = 1 ∧
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF = 1 := by
  constructor
  · intro hdegree
    have hprod :
        ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
              base.toDVF target.toDVF *
            ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
              base.toDVF target.toDVF = 1 := by
      rw [← degree_eq_ramificationIndex_mul_residueDegree base target, hdegree]
    exact ⟨Nat.eq_one_of_mul_eq_one_right hprod,
      Nat.eq_one_of_mul_eq_one_left hprod⟩
  · rintro ⟨he, hf⟩
    rw [degree_eq_ramificationIndex_mul_residueDegree base target,
      he, hf, one_mul]

/--
Establishes the identity `ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
base.toDVF target.toDVF = ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF`.
-/
theorem residueDegree_eq_degree_of_ramificationIndex_eq_one
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (h :
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF = 1) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
        base.toDVF target.toDVF =
      ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF := by
  rw [degree_eq_ramificationIndex_mul_residueDegree base target, h, one_mul]

/--
Establishes the identity `ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
base.toDVF target.toDVF = ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF`.
-/
theorem ramificationIndex_eq_degree_of_residueDegree_eq_one
    [Module.Finite base.valuationSubring target.valuationSubring]
    [IsScalarTower base.valuationSubring target.valuationSubring L]
    (h :
      ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
        base.toDVF target.toDVF = 1) :
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF =
      ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF := by
  rw [degree_eq_ramificationIndex_mul_residueDegree base target, h, mul_one]

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.IsUnramified base.toDVF
target.toDVF` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF target.toDVF
= 1`.
-/
@[simp] theorem isUnramified_iff_ramificationIndex_eq_one :
    ValuationTheory.DiscreteValuationField.ValuedExtension.IsUnramified
          base.toDVF target.toDVF ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF = 1 :=
  Iff.rfl

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.IsTotallyRamified base.toDVF
target.toDVF` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF target.toDVF =
1`.
-/
@[simp] theorem isTotallyRamified_iff_residueDegree_eq_one :
    ValuationTheory.DiscreteValuationField.ValuedExtension.IsTotallyRamified
          base.toDVF target.toDVF ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
        base.toDVF target.toDVF = 1 :=
  Iff.rfl

variable [FiniteDimensional K L]

/--
Establishes the identity `ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF = ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF
target.toDVF * ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF
target.toDVF`.
-/
theorem degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF =
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF *
        ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF :=
  (ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex_mul_residueDegree_eq_degree_of_finite_separable
      base target).symm

/-- A finite separable extension of the discrete valued fields is defectless. -/
theorem isDefectless_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.IsDefectless
      base.toDVF target.toDVF :=
  degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable base target

/--
Proves the bound `ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
base.toDVF target.toDVF ≤ ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF`.
-/
theorem ramificationIndex_le_degree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF ≤
      ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  exact ramificationIndex_le_degree base target

/--
Proves the bound `ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF
target.toDVF ≤ ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF
target.toDVF`.
-/
theorem residueDegree_le_degree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
        base.toDVF target.toDVF ≤
      ValuationTheory.DiscreteValuationField.ValuedExtension.degree
        base.toDVF target.toDVF := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      base target
  exact residueDegree_le_degree base target

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF
target.toDVF = 1` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF target.toDVF =
ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF target.toDVF`.
-/
theorem ramificationIndex_eq_one_iff_residueDegree_eq_degree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF = 1 ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF =
        ValuationTheory.DiscreteValuationField.ValuedExtension.degree
          base.toDVF target.toDVF := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  constructor
  · exact residueDegree_eq_degree_of_ramificationIndex_eq_one base target
  · intro hf
    have hdegree :=
      degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable
        base target
    have hpos := residueDegree_pos base target
    apply Nat.eq_of_mul_eq_mul_right hpos
    simpa [hf] using hdegree.symm

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF
target.toDVF = 1` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF target.toDVF
= ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF target.toDVF`.
-/
theorem residueDegree_eq_one_iff_ramificationIndex_eq_degree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF = 1 ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF =
        ValuationTheory.DiscreteValuationField.ValuedExtension.degree
          base.toDVF target.toDVF := by
  let : Module.Finite base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleFinite_target_valuationSubring_of_finite_separable
      base target
  let : Module.IsTorsionFree base.valuationSubring target.valuationSubring :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.moduleIsTorsionFree_target_valuationSubring_of_finite_separable
      base target
  constructor
  · exact ramificationIndex_eq_degree_of_residueDegree_eq_one base target
  · intro he
    have hdegree :=
      degree_eq_ramificationIndex_mul_residueDegree_of_finite_separable
        base target
    have hpos := ramificationIndex_pos base target
    apply Nat.eq_of_mul_eq_mul_left hpos
    simpa [he] using hdegree.symm

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.IsUnramified base.toDVF
target.toDVF` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree base.toDVF target.toDVF =
ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF target.toDVF`.
-/
theorem isUnramified_iff_residueDegree_eq_degree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.IsUnramified
          base.toDVF target.toDVF ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.residueDegree
          base.toDVF target.toDVF =
        ValuationTheory.DiscreteValuationField.ValuedExtension.degree
          base.toDVF target.toDVF :=
  ramificationIndex_eq_one_iff_residueDegree_eq_degree_of_finite_separable
    base target

/--
Characterizes `ValuationTheory.DiscreteValuationField.ValuedExtension.IsTotallyRamified base.toDVF
target.toDVF` by the equivalent condition
`ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex base.toDVF target.toDVF
= ValuationTheory.DiscreteValuationField.ValuedExtension.degree base.toDVF target.toDVF`.
-/
theorem isTotallyRamified_iff_ramificationIndex_eq_degree_of_finite_separable
    [Algebra.IsSeparable K L]
    [IsScalarTower base.valuationSubring target.valuationSubring L] :
    ValuationTheory.DiscreteValuationField.ValuedExtension.IsTotallyRamified
          base.toDVF target.toDVF ↔
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base.toDVF target.toDVF =
        ValuationTheory.DiscreteValuationField.ValuedExtension.degree
          base.toDVF target.toDVF :=
  residueDegree_eq_one_iff_ramificationIndex_eq_degree_of_finite_separable
    base target

end ValuedExtension
end LocalFieldTheory.DiscreteValuationField

end

end

-- Begin source: ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationIdeal
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Ramification ideals in finite complete-DVF extensions

This file records the ideal-theoretic source behind the local-field structure theory.
The base maximal ideal maps to the `e`-th power of the target maximal ideal, where
`e` is the canonical ramification index.  Every statement is expressed directly
in the ambient valued-extension context; no extension marker is involved.
-/

noncomputable section

universe u v w x

namespace LocalFieldTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField
namespace ValuedExtension
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable {K : Type u} {L : Type w} [Field K] [Field L]
variable [Algebra K L]
variable (base : CompleteDVF.{u, v} K) (target : CompleteDVF.{w, x} L)
variable [base.valuation.HasExtension target.valuation]

/-- No power of the target maximal ideal is contained in the next power.

This is the ideal-level form of the uniformizer-power separation lemma. -/
theorem target_maximalIdeal_pow_not_le_pow_succ
    {π : target.valuationSubring}
    (hπ : target.valuation.IsUniformizer (π : L)) (n : ℕ) :
    ¬ target.maximalIdeal ^ n ≤ target.maximalIdeal ^ (n + 1) := by
  intro hle
  have hπpow_mem : π ^ n ∈ target.maximalIdeal ^ n := by
    rw [target.maximalIdeal_pow_eq_span_uniformizer_pow hπ n]
    exact Ideal.mem_span_singleton_self (π ^ n)
  exact target.uniformizer_pow_not_mem_maximalIdeal_pow_succ hπ n
    (hle hπpow_mem)

/-- The image of the base maximal ideal is the `e`-th power of the target
maximal ideal. -/
theorem maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex :
    Ideal.map (integerMap base.toDVF target.toDVF) base.maximalIdeal =
      target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF := by
  rcases target.nonzero_ideal_eq_maximalIdeal_pow
      (Ideal.map (integerMap base.toDVF target.toDVF) base.maximalIdeal)
      (maximalIdeal_map_integerMap_ne_bot base.toDVF target.toDVF) with
    ⟨n, hn⟩
  have hle :
      Ideal.map (integerMap base.toDVF target.toDVF) base.maximalIdeal ≤
        target.maximalIdeal ^ n := by
    rw [hn]
  have hnot :
      ¬ Ideal.map (integerMap base.toDVF target.toDVF) base.maximalIdeal ≤
        target.maximalIdeal ^ (n + 1) := by
    intro hle_succ
    rcases target.exists_uniformizer with ⟨π, hπ⟩
    exact target_maximalIdeal_pow_not_le_pow_succ target hπ n
      (by simpa [hn] using hle_succ)
  have he : ramificationIndex base.toDVF target.toDVF = n := by
    simpa [ramificationIndex, integerMap] using
      (Ideal.ramificationIdx'_spec
        (p := base.maximalIdeal) (P := target.maximalIdeal) hle hnot)
  rw [he]
  exact hn

/-- The image of the `n`-th power of the base maximal ideal is the
`(e*n)`-th power of the target maximal ideal. -/
theorem maximalIdeal_pow_map_eq_target_maximalIdeal_pow_mul_ramificationIndex
    (n : ℕ) :
    Ideal.map (integerMap base.toDVF target.toDVF) (base.maximalIdeal ^ n) =
      target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF * n) := by
  calc
    Ideal.map (integerMap base.toDVF target.toDVF) (base.maximalIdeal ^ n) =
        (Ideal.map (integerMap base.toDVF target.toDVF) base.maximalIdeal) ^ n := by
      rw [Ideal.map_pow]
    _ = (target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF) ^ n := by
      rw [maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex base target]
    _ = target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF * n) := by
      rw [pow_mul]

/-- Elements in `m_K^n` map into `m_L^(e*n)`. -/
theorem integerMap_mem_target_maximalIdeal_pow_mul_ramificationIndex
    {n : ℕ} {x : base.valuationSubring}
    (hx : x ∈ base.maximalIdeal ^ n) :
    integerMap base.toDVF target.toDVF x ∈
      target.maximalIdeal ^ (ramificationIndex base.toDVF target.toDVF * n) := by
  rw [← maximalIdeal_pow_map_eq_target_maximalIdeal_pow_mul_ramificationIndex
    base target n]
  exact Ideal.mem_map_of_mem (integerMap base.toDVF target.toDVF) hx

/-- The image of `m_K^n` is not contained in the next target maximal-ideal
power after `m_L^(e*n)`. -/
theorem maximalIdeal_pow_map_not_le_target_next_pow_mul_ramificationIndex
    (n : ℕ) :
    ¬ Ideal.map (integerMap base.toDVF target.toDVF) (base.maximalIdeal ^ n) ≤
      target.maximalIdeal ^
        (ramificationIndex base.toDVF target.toDVF * n + 1) := by
  rw [maximalIdeal_pow_map_eq_target_maximalIdeal_pow_mul_ramificationIndex
    base target n]
  rcases target.exists_uniformizer with ⟨π, hπ⟩
  exact target_maximalIdeal_pow_not_le_pow_succ target hπ
    (ramificationIndex base.toDVF target.toDVF * n)

/-- The image of a base uniformizer generates the `e`-th target maximal-ideal
power. -/
theorem span_base_uniformizer_image_eq_target_maximalIdeal_pow_ramificationIndex
    {ϖ : base.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K)) :
    Ideal.span ({integerMap base.toDVF target.toDVF ϖ} :
        Set target.valuationSubring) =
      target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF := by
  calc
    Ideal.span ({integerMap base.toDVF target.toDVF ϖ} :
        Set target.valuationSubring) =
        Ideal.map (integerMap base.toDVF target.toDVF)
          (Ideal.span ({ϖ} : Set base.valuationSubring)) := by
      rw [Ideal.map_span, Set.image_singleton]
    _ = Ideal.map (integerMap base.toDVF target.toDVF) base.maximalIdeal := by
      rw [base.maximalIdeal_eq_span_uniformizer hϖ]
    _ = target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF :=
      maximalIdeal_map_eq_target_maximalIdeal_pow_ramificationIndex base target

/-- The image of the `n`-th power of a base uniformizer generates
`m_L^(e*n)`. -/
theorem span_base_uniformizer_pow_image_eq_target_maximalIdeal_pow_mul_ramificationIndex
    {ϖ : base.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K)) (n : ℕ) :
    Ideal.span ({integerMap base.toDVF target.toDVF (ϖ ^ n)} :
        Set target.valuationSubring) =
      target.maximalIdeal ^
        (ramificationIndex base.toDVF target.toDVF * n) := by
  calc
    Ideal.span ({integerMap base.toDVF target.toDVF (ϖ ^ n)} :
        Set target.valuationSubring) =
        Ideal.map (integerMap base.toDVF target.toDVF)
          (Ideal.span ({ϖ ^ n} : Set base.valuationSubring)) := by
      rw [Ideal.map_span, Set.image_singleton]
    _ = Ideal.map (integerMap base.toDVF target.toDVF)
        (base.maximalIdeal ^ n) := by
      rw [base.maximalIdeal_pow_eq_span_uniformizer_pow hϖ n]
    _ = target.maximalIdeal ^
        (ramificationIndex base.toDVF target.toDVF * n) :=
      maximalIdeal_pow_map_eq_target_maximalIdeal_pow_mul_ramificationIndex
        base target n

/-- The image of a base uniformizer lies in the `e`-th target maximal-ideal
power. -/
theorem base_uniformizer_image_mem_target_maximalIdeal_pow_ramificationIndex
    {ϖ : base.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K)) :
    integerMap base.toDVF target.toDVF ϖ ∈
      target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF := by
  rw [← span_base_uniformizer_image_eq_target_maximalIdeal_pow_ramificationIndex
    base target hϖ]
  exact Ideal.mem_span_singleton_self (integerMap base.toDVF target.toDVF ϖ)

/-- The image of a base uniformizer has exact target maximal-ideal order `e`:
it is not in the next power. -/
theorem base_uniformizer_image_not_mem_target_maximalIdeal_pow_succ_ramificationIndex
    {ϖ : base.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K)) :
    integerMap base.toDVF target.toDVF ϖ ∉
      target.maximalIdeal ^
        (ramificationIndex base.toDVF target.toDVF + 1) := by
  intro hx
  have hspan :
      Ideal.span ({integerMap base.toDVF target.toDVF ϖ} :
          Set target.valuationSubring) =
        target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF :=
    span_base_uniformizer_image_eq_target_maximalIdeal_pow_ramificationIndex
      base target hϖ
  have hspan_le :
      Ideal.span ({integerMap base.toDVF target.toDVF ϖ} :
          Set target.valuationSubring) ≤
        target.maximalIdeal ^
          (ramificationIndex base.toDVF target.toDVF + 1) := by
    rw [Ideal.span_le]
    intro y hy
    have hy_eq : y = integerMap base.toDVF target.toDVF ϖ := by
      simpa using hy
    simpa [hy_eq] using hx
  rcases target.exists_uniformizer with ⟨π, hπ⟩
  exact target_maximalIdeal_pow_not_le_pow_succ target hπ
    (ramificationIndex base.toDVF target.toDVF)
    (by simpa [hspan] using hspan_le)

/-- The image of a base uniformizer is a unit multiple of the `e`-th power of
any target uniformizer. -/
theorem exists_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image
    {ϖ : base.valuationSubring} {π : target.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K))
    (hπ : target.valuation.IsUniformizer (π : L)) :
    ∃ u : target.valuationSubringˣ,
      integerMap base.toDVF target.toDVF ϖ =
        (u : target.valuationSubring) *
          π ^ ramificationIndex base.toDVF target.toDVF := by
  have hspan :
      Ideal.span ({integerMap base.toDVF target.toDVF ϖ} :
          Set target.valuationSubring) =
        target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF :=
    span_base_uniformizer_image_eq_target_maximalIdeal_pow_ramificationIndex
      base target hϖ
  have hx_mem :
      integerMap base.toDVF target.toDVF ϖ ∈
        target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF :=
    base_uniformizer_image_mem_target_maximalIdeal_pow_ramificationIndex
      base target hϖ
  rcases
      (target.mem_maximalIdeal_pow_iff_uniformizer_pow_dvd hπ
        (ramificationIndex base.toDVF target.toDVF)).1 hx_mem with
    ⟨u, hu⟩
  have hu_unit : IsUnit u := by
    by_contra hnot_unit
    have hu_mem : u ∈ target.maximalIdeal := by
      by_contra hnot_mem
      exact hnot_unit ((IsLocalRing.notMem_maximalIdeal (x := u)).1 hnot_mem)
    have hπpow_mem :
        π ^ ramificationIndex base.toDVF target.toDVF ∈
          target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF := by
      rw [target.maximalIdeal_pow_eq_span_uniformizer_pow hπ
        (ramificationIndex base.toDVF target.toDVF)]
      exact Ideal.mem_span_singleton_self
        (π ^ ramificationIndex base.toDVF target.toDVF)
    have hx_deep :
        integerMap base.toDVF target.toDVF ϖ ∈
          target.maximalIdeal ^
            (ramificationIndex base.toDVF target.toDVF + 1) := by
      rw [hu]
      have hmul :
          π ^ ramificationIndex base.toDVF target.toDVF * u ∈
            target.maximalIdeal ^ ramificationIndex base.toDVF target.toDVF *
              target.maximalIdeal :=
        Ideal.mul_mem_mul hπpow_mem hu_mem
      simpa [pow_succ] using hmul
    have hspan_le :
        Ideal.span ({integerMap base.toDVF target.toDVF ϖ} :
            Set target.valuationSubring) ≤
          target.maximalIdeal ^
            (ramificationIndex base.toDVF target.toDVF + 1) := by
      rw [Ideal.span_le]
      intro y hy
      have hy_eq : y = integerMap base.toDVF target.toDVF ϖ := by
        simpa using hy
      simpa [hy_eq] using hx_deep
    exact target_maximalIdeal_pow_not_le_pow_succ target hπ
      (ramificationIndex base.toDVF target.toDVF)
      (by simpa [hspan] using hspan_le)
  rcases hu_unit with ⟨uunit, huunit⟩
  refine ⟨uunit, ?_⟩
  simpa [huunit, mul_comm] using hu

/-- Powers of a base uniformizer map to unit multiples of the corresponding
target uniformizer power. -/
theorem exists_unit_mul_target_uniformizer_pow_mul_eq_base_uniformizer_pow_image
    {ϖ : base.valuationSubring} {π : target.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K))
    (hπ : target.valuation.IsUniformizer (π : L)) (n : ℕ) :
    ∃ u : target.valuationSubringˣ,
      integerMap base.toDVF target.toDVF (ϖ ^ n) =
        (u : target.valuationSubring) *
          π ^ (ramificationIndex base.toDVF target.toDVF * n) := by
  rcases exists_unit_mul_target_uniformizer_pow_eq_base_uniformizer_image
      base target hϖ hπ with ⟨u, hu⟩
  refine ⟨u ^ n, ?_⟩
  calc
    integerMap base.toDVF target.toDVF (ϖ ^ n) =
        integerMap base.toDVF target.toDVF ϖ ^ n := by
      rw [map_pow]
    _ = ((u : target.valuationSubring) *
          π ^ ramificationIndex base.toDVF target.toDVF) ^ n := by
      rw [hu]
    _ = (u : target.valuationSubring) ^ n *
          (π ^ ramificationIndex base.toDVF target.toDVF) ^ n := by
      rw [mul_pow]
    _ = ((u ^ n : target.valuationSubringˣ) : target.valuationSubring) *
          π ^ (ramificationIndex base.toDVF target.toDVF * n) := by
      rw [pow_mul]
      simp

/-- The image of a power of a base uniformizer lies in the corresponding
target maximal-ideal power. -/
theorem base_uniformizer_pow_image_mem_target_maximalIdeal_pow_mul_ramificationIndex
    {ϖ : base.valuationSubring} {π : target.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K))
    (hπ : target.valuation.IsUniformizer (π : L)) (n : ℕ) :
    integerMap base.toDVF target.toDVF (ϖ ^ n) ∈
      target.maximalIdeal ^
        (ramificationIndex base.toDVF target.toDVF * n) := by
  rcases
      exists_unit_mul_target_uniformizer_pow_mul_eq_base_uniformizer_pow_image
        base target hϖ hπ n with
    ⟨u, hu⟩
  rw [hu, target.maximalIdeal_pow_eq_span_uniformizer_pow hπ]
  exact Ideal.mul_mem_left _ (u : target.valuationSubring)
    (Ideal.mem_span_singleton_self
      (π ^ (ramificationIndex base.toDVF target.toDVF * n)))

/-- The image of a power of a base uniformizer has exact target
maximal-ideal order `e*n`. -/
theorem base_uniformizer_pow_image_not_mem_target_next_pow_mul_ramificationIndex
    {ϖ : base.valuationSubring} {π : target.valuationSubring}
    (hϖ : base.valuation.IsUniformizer (ϖ : K))
    (hπ : target.valuation.IsUniformizer (π : L)) (n : ℕ) :
    integerMap base.toDVF target.toDVF (ϖ ^ n) ∉
      target.maximalIdeal ^
        (ramificationIndex base.toDVF target.toDVF * n + 1) := by
  rcases
      exists_unit_mul_target_uniformizer_pow_mul_eq_base_uniformizer_pow_image
        base target hϖ hπ n with
    ⟨u, hu⟩
  intro hx
  have hpow :
      (u : target.valuationSubring) *
        π ^ (ramificationIndex base.toDVF target.toDVF * n) ∈
        target.maximalIdeal ^
          (ramificationIndex base.toDVF target.toDVF * n + 1) := by
    simpa [hu] using hx
  have hu_unit : IsUnit (u : target.valuationSubring) := u.isUnit
  let I : Ideal target.valuationSubring :=
    target.maximalIdeal ^
      (ramificationIndex base.toDVF target.toDVF * n + 1)
  have hpowI :
      (u : target.valuationSubring) *
        π ^ (ramificationIndex base.toDVF target.toDVF * n) ∈ I := by
    simpa [I] using hpow
  have hpow' :
      π ^ (ramificationIndex base.toDVF target.toDVF * n) ∈
        target.maximalIdeal ^
          (ramificationIndex base.toDVF target.toDVF * n + 1) := by
    have hpiI :
        π ^ (ramificationIndex base.toDVF target.toDVF * n) ∈ I :=
      (I.unit_mul_mem_iff_mem hu_unit).1 hpowI
    simpa [I] using hpiI
  exact target.uniformizer_pow_not_mem_maximalIdeal_pow_succ hπ
    (ramificationIndex base.toDVF target.toDVF * n) hpow'

end ValuedExtension
end LocalFieldTheory.DiscreteValuationField

end

end
