-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicLocalization
public import DZ436.P0050
public import DZ436.P0056
public import DZ436.P0052
public import Mathlib.FieldTheory.SeparableClosure
public import DZ436.P0015
public import DZ436.P0040
public import Mathlib.FieldTheory.Galois.Abelian
public import DZ436.P0046

@[expose] public section

-- Begin source: ValuedFieldTheory.Ramification.GaloisValuation.ClosedFixingSubgroup
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Closed fixing subgroups

This module packages the closed subgroup attached to an intermediate field in
the Krull topology.
-/

noncomputable section

namespace RamificationTheory

/-- The closed fixing subgroup attached to an intermediate field. -/
@[implicit_reducible]
noncomputable def closedFixingSubgroup
    (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (K : IntermediateField k Ω) : ClosedSubgroup Gal(Ω/k) :=
  ⟨K.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed K⟩

end RamificationTheory

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.DecompositionFieldLocalization
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Decomposition-field value and residue comparison

This file identifies the decomposition field with the literal intersection
`L ∩ K_v` inside the algebraic localization `L_w`.  It then records the
canonical residue-field isomorphism and equality of absolute-value ranges in
the nonarchimedean case.
-/

noncomputable section

universe u v

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]

section LocalizationGalois

variable [IsGalois K L]
variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
  (w : AbsoluteValueExtension vK L)

local instance proposition98CompletionBaseAlgebra : Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.1

local instance proposition98CompletionBaseSMul : SMul K w.1.Completion :=
  (AbsoluteValue.extensionCompletionAlgebra (K := K) w.1).toSMul

local instance proposition98CompletionAlgebra : Algebra vK.Completion w.1.Completion :=
  AbsoluteValue.completionAlgebra vK w.1 w.2

 abbrev decompositionFieldAlgebraicLocalization : IntermediateField vK.Completion w.1.Completion :=
  AbsoluteValue.algebraicLocalization vK w.1 w.2

 abbrev decompositionFieldAlgebraicLocalizationEmbedding : L →+* decompositionFieldAlgebraicLocalization vK w :=
  AbsoluteValue.toAlgebraicLocalization vK w.1 w.2

local instance proposition98LocalizationBaseAlgebra : Algebra K (decompositionFieldAlgebraicLocalization vK w) :=
  ((algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w)).comp
    (algebraMap K vK.Completion)).toAlgebra

local instance proposition98LocalizationScalarTower :
    IsScalarTower K vK.Completion (decompositionFieldAlgebraicLocalization vK w) :=
  IsScalarTower.of_algebraMap_eq' (by
    ext x
    rfl)

/-- The dense copy of `L` in the localization, as a `K`-algebra embedding
for the scalar tower `K → K_v → L_w`. -/
def decompositionField_toLocalizationAlgHom :
    L →ₐ[K] decompositionFieldAlgebraicLocalization vK w where
  __ := decompositionFieldAlgebraicLocalizationEmbedding vK w
  commutes' x := AbsoluteValue.toAlgebraicLocalization_algebraMap vK w.1 w.2 x

omit [IsGalois K L] in
/-- The localization is generated over `K_v` by the subtype-valued copy of
`L`, not only by its ambient-completion representatives. -/
theorem decompositionField_localization_adjoin_range_eq_top :
    IntermediateField.adjoin vK.Completion
      (Set.range (decompositionFieldAlgebraicLocalizationEmbedding vK w)) = ⊤ := by
  let E := decompositionFieldAlgebraicLocalization vK w
  apply IntermediateField.lift_injective E
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
  change IntermediateField.adjoin vK.Completion
      (Subtype.val '' Set.range (decompositionFieldAlgebraicLocalizationEmbedding vK w)) =
    AbsoluteValue.algebraicLocalization vK w.1 w.2
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨decompositionFieldAlgebraicLocalizationEmbedding vK w x, ⟨x, rfl⟩, rfl⟩

omit hvK in
/-- Every generator coming from `L` is separable over `K_v`. -/
theorem decompositionField_toLocalization_isSeparable (x : L) :
    IsSeparable vK.Completion (decompositionFieldAlgebraicLocalizationEmbedding vK w x) := by
  have hx : IsSeparable K
      (decompositionField_toLocalizationAlgHom vK w x) :=
    (Algebra.IsSeparable.isSeparable K x).map
      (decompositionField_toLocalizationAlgHom vK w)
      (decompositionField_toLocalizationAlgHom vK w).injective
  exact IsSeparable.tower_top vK.Completion hx

omit hvK in
/-- Every generator coming from `L` has its `K_v`-minimal polynomial split
inside the localization. -/
theorem decompositionField_toLocalization_minpoly_splits (x : L) :
    ((minpoly vK.Completion (decompositionFieldAlgebraicLocalizationEmbedding vK w x)).map
      (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w))).Splits := by
  let i := decompositionField_toLocalizationAlgHom vK w
  have hxint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hsK : ((minpoly K x).map
      (algebraMap K (decompositionFieldAlgebraicLocalization vK w))).Splits := by
    have hi : i.toRingHom.comp (algebraMap K L) =
        algebraMap K (decompositionFieldAlgebraicLocalization vK w) := i.comp_algebraMap
    have hs := (Normal.splits (F := K) (K := L) inferInstance x).map
      i.toRingHom
    simpa only [Polynomial.map_map, hi] using hs
  have hsTower : (((minpoly K x).map (algebraMap K vK.Completion)).map
      (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w))).Splits := by
    simpa only [Polynomial.map_map,
      IsScalarTower.algebraMap_eq K vK.Completion (decompositionFieldAlgebraicLocalization vK w)] using hsK
  have hdvd : minpoly vK.Completion (decompositionFieldAlgebraicLocalizationEmbedding vK w x) ∣
      (minpoly K x).map (algebraMap K vK.Completion) := by
    have h := minpoly.dvd_map_of_isScalarTower K vK.Completion
      (decompositionFieldAlgebraicLocalizationEmbedding vK w x)
    have hmin : minpoly K (decompositionFieldAlgebraicLocalizationEmbedding vK w x) = minpoly K x :=
      minpoly.algHom_eq i i.injective x
    rwa [hmin] at h
  exact hsTower.of_dvd
    (Polynomial.map_ne_zero
      (Polynomial.map_ne_zero (minpoly.ne_zero hxint)))
    ((Polynomial.map_dvd_map' _).mpr hdvd)

omit hvK in
/-- The algebraic localization of a Galois extension is normal over the
completed base field, with no finite-degree hypothesis. -/
theorem decompositionField_localization_normal :
    Normal vK.Completion (decompositionFieldAlgebraicLocalization vK w) := by
  let : Algebra.IsAlgebraic vK.Completion (decompositionFieldAlgebraicLocalization vK w) :=
    AbsoluteValue.algebraicLocalization_isAlgebraic vK w.1 w.2
  rw [normal_iff]
  intro z
  refine ⟨Algebra.IsIntegral.isIntegral z, ?_⟩
  apply IntermediateField.splits_of_mem_adjoin
      (F := vK.Completion) (K := decompositionFieldAlgebraicLocalization vK w)
      (L := decompositionFieldAlgebraicLocalization vK w)
      (S := Set.range (decompositionFieldAlgebraicLocalizationEmbedding vK w))
  · intro y hy
    rcases hy with ⟨x, rfl⟩
    exact ⟨(decompositionField_toLocalization_isSeparable vK w x).isIntegral,
      decompositionField_toLocalization_minpoly_splits vK w x⟩
  · rw [decompositionField_localization_adjoin_range_eq_top vK w]
    trivial

omit hvK in
/-- The algebraic localization of a Galois extension is separable over the
completed base field, with no finite-degree hypothesis. -/
theorem decompositionField_localization_separable :
    Algebra.IsSeparable vK.Completion (decompositionFieldAlgebraicLocalization vK w) := by
  let S := Set.range (decompositionFieldAlgebraicLocalizationEmbedding vK w)
  have hS : Algebra.IsSeparable vK.Completion
      (IntermediateField.adjoin vK.Completion S) :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable
      (F := vK.Completion) (E := decompositionFieldAlgebraicLocalization vK w)).mpr fun y hy => by
      rcases hy with ⟨x, rfl⟩
      exact decompositionField_toLocalization_isSeparable vK w x
  let : Algebra.IsSeparable vK.Completion
      (IntermediateField.adjoin vK.Completion S) := hS
  refine ⟨fun z => ?_⟩
  have hz : z ∈ IntermediateField.adjoin vK.Completion S := by
    rw [decompositionField_localization_adjoin_range_eq_top vK w]
    trivial
  exact IntermediateField.isSeparable_of_mem_isSeparable vK.Completion
    (decompositionFieldAlgebraicLocalization vK w) hz

omit hvK in
/-- The algebraic localization of a Galois extension is Galois over `K_v`.
This permits the fixed-field argument in infinite degree. -/
theorem algebraicLocalization_isGalois :
    IsGalois vK.Completion (decompositionFieldAlgebraicLocalization vK w) :=
  isGalois_iff.mpr
    ⟨decompositionField_localization_separable vK w,
      decompositionField_localization_normal vK w⟩

/-- The copy of `K_v` as an actual subfield of the algebraic localization. -/
abbrev decompositionField_completionImageSubfield :
    Subfield (decompositionFieldAlgebraicLocalization vK w) :=
  (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w)).fieldRange

include hvK

/-- The decomposition-field extension comparison, comap form: an element of `L` lies in the
decomposition field exactly when its image in `L_w` belongs to the embedded
copy of `K_v`. -/
theorem decompositionField_decompositionField_eq_completionImage_comap :
    (decompositionField_completionImageSubfield vK w).comap
        (decompositionFieldAlgebraicLocalizationEmbedding vK w) =
      (absoluteValueDecompositionField K w.1).toSubfield := by
  let : IsGalois vK.Completion (decompositionFieldAlgebraicLocalization vK w) :=
    algebraicLocalization_isGalois vK w
  ext x
  change decompositionFieldAlgebraicLocalizationEmbedding vK w x ∈
      Set.range (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w)) ↔
    x ∈ absoluteValueDecompositionField K w.1
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed,
    mem_absoluteValueDecompositionField_iff]
  constructor
  · intro hfixed σ hσ
    let δ : absoluteValueDecompositionGroup K w.1 := ⟨σ, hσ⟩
    apply (decompositionFieldAlgebraicLocalizationEmbedding vK w).injective
    calc
      decompositionFieldAlgebraicLocalizationEmbedding vK w (σ x) =
          decompositionGroupEquivAlgebraicLocalizationAut vK hvK w δ
            (decompositionFieldAlgebraicLocalizationEmbedding vK w x) :=
        (localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x).symm
      _ = decompositionFieldAlgebraicLocalizationEmbedding vK w x := hfixed _
  · intro hZ τ
    let δ : absoluteValueDecompositionGroup K w.1 :=
      (decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).symm τ
    have hδ : ((δ : L ≃ₐ[K] L) x) = x := hZ δ δ.property
    calc
      τ (decompositionFieldAlgebraicLocalizationEmbedding vK w x) =
          decompositionGroupEquivAlgebraicLocalizationAut vK hvK w δ
            (decompositionFieldAlgebraicLocalizationEmbedding vK w x) := by
        rw [MulEquiv.apply_symm_apply]
      _ = decompositionFieldAlgebraicLocalizationEmbedding vK w ((δ : L ≃ₐ[K] L) x) :=
        localizationRamificationGroups_decompositionGroupEquiv_toLocalization
          vK hvK w δ x
      _ = decompositionFieldAlgebraicLocalizationEmbedding vK w x := congrArg (decompositionFieldAlgebraicLocalizationEmbedding vK w) hδ

/-- The decomposition-field extension comparison, literal intersection form inside `L_w`:
the image of `Z_w` is the infimum of the images of `L` and `K_v`. -/
theorem decompositionField_decompositionField_image_eq_intersection :
    (decompositionFieldAlgebraicLocalizationEmbedding vK w).fieldRange ⊓
        decompositionField_completionImageSubfield vK w =
      (absoluteValueDecompositionField K w.1).toSubfield.map
        (decompositionFieldAlgebraicLocalizationEmbedding vK w) := by
  calc
    (decompositionFieldAlgebraicLocalizationEmbedding vK w).fieldRange ⊓
        decompositionField_completionImageSubfield vK w =
      decompositionField_completionImageSubfield vK w ⊓
        (decompositionFieldAlgebraicLocalizationEmbedding vK w).fieldRange := by rw [inf_comm]
    _ = ((decompositionField_completionImageSubfield vK w).comap
        (decompositionFieldAlgebraicLocalizationEmbedding vK w)).map (decompositionFieldAlgebraicLocalizationEmbedding vK w) :=
      (Subfield.map_comap_eq (decompositionFieldAlgebraicLocalizationEmbedding vK w)
        (decompositionField_completionImageSubfield vK w)).symm
    _ = (absoluteValueDecompositionField K w.1).toSubfield.map
        (decompositionFieldAlgebraicLocalizationEmbedding vK w) := by
      rw [decompositionField_decompositionField_eq_completionImage_comap
        vK hvK w]

omit hvK

omit [IsGalois K L] in
/-- Nonarchimedeanness passes from the exact base valuation to its extension
`w`; this uses only the bounded-natural-number definition. -/
theorem absoluteValueExtension_nonarchimedean_of_base
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1 := by
  rcases hv with ⟨C, hC⟩
  refine ⟨C, fun n => ?_⟩
  have hext := w.2 (n : K)
  simpa using hext.trans_le (hC n)

omit [IsGalois K L] in
/-- Nonarchimedeanness also passes to the restriction of `w` to `Z_w`. -/
theorem decompositionField_decompositionField_nonarchimedean
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1
        (absoluteValueDecompositionField K w.1)) := by
  rcases absoluteValueExtension_nonarchimedean_of_base vK w hv with ⟨C, hC⟩
  exact ⟨C, fun n => by simpa using hC n⟩

/-- The norm absolute value on `K_v` is nonarchimedean whenever `v` is. -/
theorem decompositionField_completion_nonarchimedean
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (AbsoluteValue.completionAbsoluteValue vK) :=
  (AbsoluteValue.isNonarchimedean_iff_bounded_nat
    (AbsoluteValue.completionAbsoluteValue vK)).1
    (AbsoluteValue.completionAbsoluteValue_isNonarchimedean vK
      ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv))

/-- Completion does not enlarge the range of a nonarchimedean absolute
value.  This provides the value-group equality used in the decomposition-field extension comparison. -/
theorem decompositionField_completionAbsoluteValue_range_eq
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Set.range (AbsoluteValue.completionAbsoluteValue vK) = Set.range vK :=
  AbsoluteValue.completionAbsoluteValue_range_eq vK
    ((AbsoluteValue.isNonarchimedean_iff_bounded_nat vK).2 hv)

include hvK

/-- The decomposition-field extension comparison, value-group form: `w|Z_w` and `v` have literally
the same range in `ℝ`. -/
theorem decompositionField_decompositionField_valueRange_eq
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Set.range
        (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1
          (absoluteValueDecompositionField K w.1)) =
      Set.range vK := by
  let Z := absoluteValueDecompositionField K w.1
  let wZ := AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1 Z
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  apply Set.Subset.antisymm
  · rintro r ⟨z, rfl⟩
    have hz : (z : L) ∈ Z.toSubfield := z.property
    rw [← decompositionField_decompositionField_eq_completionImage_comap
      vK hvK w] at hz
    rcases hz with ⟨y, hy⟩
    have hvalue : wZ z = AbsoluteValue.completionAbsoluteValue vK y := by
      calc
        wZ z = aE (decompositionFieldAlgebraicLocalizationEmbedding vK w (z : L)) :=
          (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 (z : L)).symm
        _ = aE (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w) y) := by
          rw [hy]
        _ = AbsoluteValue.completionAbsoluteValue vK y :=
          AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y
    rw [hvalue]
    exact (Set.ext_iff.mp
      (decompositionField_completionAbsoluteValue_range_eq vK hv)
      (AbsoluteValue.completionAbsoluteValue vK y)).mp ⟨y, rfl⟩
  · rintro r ⟨x, rfl⟩
    refine ⟨algebraMap K Z x, ?_⟩
    change w.1 (algebraMap Z L (algebraMap K Z x)) = vK x
    rw [← IsScalarTower.algebraMap_apply K Z L, w.2 x]

omit hvK

/-- The valuation subring of the nonarchimedean base absolute value. -/
abbrev decompositionField_baseValuationSubring
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    _root_.ValuationSubring K :=
  absoluteValueValuationSubring vK hv

/-- The valuation subring of `w|Z_w`. -/
abbrev decompositionField_decompositionFieldValuationSubring
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    _root_.ValuationSubring (absoluteValueDecompositionField K w.1) :=
  absoluteValueValuationSubring
    (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1
      (absoluteValueDecompositionField K w.1))
    (decompositionField_decompositionField_nonarchimedean vK w hv)

/-- The canonical local homomorphism between the two valuation subrings in
the decomposition-field extension comparison. -/
def decompositionField_decompositionField_integerMap
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    decompositionField_baseValuationSubring vK hv →+*
      decompositionField_decompositionFieldValuationSubring vK w hv := by
  let Z := absoluteValueDecompositionField K w.1
  let AK := decompositionField_baseValuationSubring vK hv
  let AZ := decompositionField_decompositionFieldValuationSubring vK w hv
  apply RingHom.codRestrict ((algebraMap K Z).comp AK.subtype) AZ
  intro x
  rw [mem_absoluteValueValuationSubring_iff]
  change w.1 (algebraMap Z L (algebraMap K Z x)) ≤ 1
  rw [← IsScalarTower.algebraMap_apply K Z L, w.2]
  exact (mem_absoluteValueValuationSubring_iff
    vK hv x).mp x.property

omit [IsGalois K L] in
@[simp] theorem decompositionField_decompositionField_integerMap_apply
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK)
    (x : decompositionField_baseValuationSubring vK hv) :
    ((decompositionField_decompositionField_integerMap vK w hv x :
        decompositionField_decompositionFieldValuationSubring vK w hv) :
      absoluteValueDecompositionField K w.1) =
      algebraMap K (absoluteValueDecompositionField K w.1) (x : K) :=
  rfl

/-- The valuation-ring map in the decomposition-field extension comparison is local. -/
instance decompositionField_decompositionField_integerMap_isLocalHom
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalHom (decompositionField_decompositionField_integerMap vK w hv) where
  map_nonunit x hx := by
    rw [← IsLocalRing.notMem_maximalIdeal] at hx ⊢
    intro hxmax
    apply hx
    have hxabs : vK (x : K) < 1 :=
      (absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one
        vK hv x).mp hxmax
    rw [absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]
    rw [decompositionField_decompositionField_integerMap_apply]
    change w.1 (algebraMap
      (absoluteValueDecompositionField K w.1) L
      (algebraMap K (absoluteValueDecompositionField K w.1) (x : K))) < 1
    rw [← IsScalarTower.algebraMap_apply K
      (absoluteValueDecompositionField K w.1) L, w.2]
    exact hxabs

/-- The induced canonical map of actual residue fields. -/
def decompositionField_decompositionField_residueMap
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalRing.ResidueField (decompositionField_baseValuationSubring vK hv) →+*
      IsLocalRing.ResidueField
        (decompositionField_decompositionFieldValuationSubring vK w hv) :=
  IsLocalRing.ResidueField.map
    (decompositionField_decompositionField_integerMap vK w hv)

include hvK

/-- The canonical residue-field map in the decomposition-field extension comparison is surjective.
The proof chooses a representative in `K_v`, then approximates
it modulo the maximal ideal by an element of `K`. -/
theorem decompositionField_decompositionField_residueMap_surjective
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    Function.Surjective
      (decompositionField_decompositionField_residueMap vK w hv) := by
  let Z := absoluteValueDecompositionField K w.1
  let AK := decompositionField_baseValuationSubring vK hv
  let AZ := decompositionField_decompositionFieldValuationSubring vK w hv
  let f := decompositionField_decompositionField_integerMap vK w hv
  let aK := AbsoluteValue.completionAbsoluteValue vK
  let aE := AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
  let vId : AbsoluteValueExtension vK K := ⟨vK, fun _ => rfl⟩
  intro q
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective q
  have hzmem : ((z : Z) : L) ∈ Z.toSubfield := (z : Z).property
  rw [← decompositionField_decompositionField_eq_completionImage_comap
    vK hvK w] at hzmem
  rcases hzmem with ⟨y, hy⟩
  have hzle :
      (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1 Z)
        (z : Z) ≤ 1 :=
    (mem_absoluteValueValuationSubring_iff
      _ (decompositionField_decompositionField_nonarchimedean vK w hv) _).mp
        z.property
  have hyle : aK y ≤ 1 := by
    calc
      aK y = aE (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w) y) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 y).symm
      _ = aE (decompositionFieldAlgebraicLocalizationEmbedding vK w ((z : Z) : L)) := by rw [hy]
      _ = w.1 ((z : Z) : L) :=
        AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _
      _ ≤ 1 := hzle
  obtain ⟨x, hx⟩ :=
    (AbsoluteValue.denseRange_toCompletion vId.1).exists_dist_lt
      y (show (0 : ℝ) < 1 by norm_num)
  have hclose : aK (y - algebraMap K vK.Completion x) < 1 := by
    change ‖y - AbsoluteValue.toCompletion vId.1 x‖ < 1
    simpa only [dist_eq_norm] using hx
  have hstrong : LubinTate.Valuations.StrongTriangle aK :=
    LubinTate.Valuations.strong_triangle_of_nonarchimedean aK
      (decompositionField_completion_nonarchimedean vK hv)
  have hxle : aK (algebraMap K vK.Completion x) ≤ 1 := by
    calc
      aK (algebraMap K vK.Completion x) =
          aK (y + -(y - algebraMap K vK.Completion x)) := by
        congr 1
        ring
      _ ≤ max (aK y) (aK (-(y - algebraMap K vK.Completion x))) :=
        hstrong _ _
      _ = max (aK y) (aK (y - algebraMap K vK.Completion x)) := by
        rw [AbsoluteValue.map_neg]
      _ ≤ 1 := max_le hyle hclose.le
  have hxbase : vK x ≤ 1 := by
    rw [← AbsoluteValue.completionAbsoluteValue_coe vK x]
    exact hxle
  let xA : AK :=
    ⟨x, (mem_absoluteValueValuationSubring_iff
      vK hv x).mpr hxbase⟩
  refine ⟨IsLocalRing.residue AK xA, ?_⟩
  change IsLocalRing.ResidueField.map f (IsLocalRing.residue AK xA) =
    IsLocalRing.residue AZ z
  rw [IsLocalRing.ResidueField.map_residue]
  rw [ValuationTheory.DiscreteValuationField.ResidueField.residue_eq_residue_iff_sub_mem_maximalIdeal]
  rw [absoluteValueValuationSubring_mem_maximalIdeal_iff_abs_lt_one]
  calc
    (AlgebraicNumberTheory.Valuations.absoluteValueRestrictIntermediateField w.1 Z)
        (((f xA : AZ) : Z) - (z : Z)) =
      aE (decompositionFieldAlgebraicLocalizationEmbedding vK w
        ((((f xA : AZ) : Z) - (z : Z) : Z) : L)) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _).symm
    _ = aE (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w)
        (algebraMap K vK.Completion x - y)) := by
      congr 1
      rw [map_sub (algebraMap vK.Completion (decompositionFieldAlgebraicLocalization vK w))]
      dsimp [f]
      dsimp [xA]
      rw [map_sub, AbsoluteValue.toAlgebraicLocalization_algebraMap, ← hy]
    _ = aK (algebraMap K vK.Completion x - y) :=
      AbsoluteValue.algebraicLocalizationAbsoluteValue_extends vK w.1 w.2 _
    _ = aK (y - algebraMap K vK.Completion x) := by
      rw [← AbsoluteValue.map_neg]
      congr 1
      ring
    _ < 1 := hclose

/-- The decomposition-field extension comparison, residue-field form: the canonical residue map is an
isomorphism of the actual residue fields. -/
def decompositionField_decompositionField_residueFieldEquiv
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK) :
    IsLocalRing.ResidueField (decompositionField_baseValuationSubring vK hv) ≃+*
      IsLocalRing.ResidueField
        (decompositionField_decompositionFieldValuationSubring vK w hv) :=
  ValuationTheory.DiscreteValuationField.ResidueField.ringEquivOfSurjective
    (decompositionField_decompositionField_integerMap vK w hv)
    (decompositionField_decompositionField_residueMap_surjective vK hvK w hv)

@[simp] theorem decompositionField_decompositionField_residueFieldEquiv_apply
    (hv : LubinTate.Valuations.NonarchimedeanAbsoluteValue vK)
    (x : IsLocalRing.ResidueField
      (decompositionField_baseValuationSubring vK hv)) :
    decompositionField_decompositionField_residueFieldEquiv vK hvK w hv x =
      decompositionField_decompositionField_residueMap vK w hv x :=
  rfl

omit hvK

end LocalizationGalois

end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.PadicLocalization
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Localizations at rational p-adic absolute values

This file collects the reusable algebra, finiteness, Galois, and
nonarchimedean facts needed to compare a global algebraic localization with
an extension of `ℚ_[p]`.
-/

noncomputable section

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations

/-- Transport an algebra structure across an equivalence of its base ring. -/
@[reducible] noncomputable def transportedAlgebraAlongRingEquiv
    {K K' E : Type*} [CommSemiring K] [CommSemiring K'] [CommSemiring E]
    [Algebra K E] (e : K ≃+* K') : Algebra K' E :=
  ((algebraMap K E).comp e.symm.toRingHom).toAlgebra

/-- The transported algebra map is the original algebra map precomposed with
the inverse base-ring equivalence. -/
@[simp]
theorem transportedAlgebraAlongRingEquiv_algebraMap
    {K K' E : Type*} [CommSemiring K] [CommSemiring K'] [CommSemiring E]
    [Algebra K E] (e : K ≃+* K') (x : K') :
    @algebraMap K' E _ _ (transportedAlgebraAlongRingEquiv e) x =
      algebraMap K E (e.symm x) :=
  rfl

variable (p : ℕ) [Fact p.Prime]
variable (L : Type) [Field L] [Algebra ℚ L]
  [FiniteDimensional ℚ L] [IsAbelianGalois ℚ L]

/-- The localization of a finite global extension is finite over the
completed base field. -/
theorem globalPadicLocalizationModuleFinite
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L) :
    let vK := Rat.AbsoluteValue.padic p
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
    letI : SMul ℚ w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    Module.Finite vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) := by
  let vK := Rat.AbsoluteValue.padic p
  let hvK := padicAbsoluteValue_isNontrivial p
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  let : SMul ℚ w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let : Module.Finite vK.Completion w.1.Completion :=
    completionModuleFinite vK hvK w
  exact FiniteDimensional.of_injective E.val.toLinearMap E.val.injective

omit [FiniteDimensional ℚ L] in
/-- The localization of a finite abelian global extension is abelian Galois
over the completed base. -/
theorem globalPadicLocalization_isAbelianGalois
    (w : AbsoluteValueExtension (Rat.AbsoluteValue.padic p) L) :
    let vK := Rat.AbsoluteValue.padic p
    letI hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
    letI : SMul ℚ w.1.Completion := hK.toSMul
    letI := AbsoluteValue.completionAlgebra vK w.1 w.2
    IsAbelianGalois vK.Completion
      (AbsoluteValue.algebraicLocalization vK w.1 w.2) := by
  let vK := Rat.AbsoluteValue.padic p
  let hvK := padicAbsoluteValue_isNontrivial p
  let hK := AbsoluteValue.extensionCompletionAlgebra (K := ℚ) w.1
  let : SMul ℚ w.1.Completion := hK.toSMul
  let := AbsoluteValue.completionAlgebra vK w.1 w.2
  let E := AbsoluteValue.algebraicLocalization vK w.1 w.2
  let : IsGalois vK.Completion E :=
    algebraicLocalization_isGalois vK w
  let e := decompositionGroupEquivAlgebraicLocalizationAut vK hvK w
  exact
    { is_comm.comm := fun σ τ ↦ by
        apply e.symm.injective
        rw [map_mul, map_mul]
        apply Subtype.ext
        exact
          (inferInstance :
            IsMulCommutative (L ≃ₐ[ℚ] L)).is_comm.comm _ _
    }

/-- The rational `p`-adic absolute value is nonarchimedean in the bounded
natural-number sense used by the ramification API. -/
theorem rationalPadicAbsoluteValue_nonarchimedean :
    LubinTate.Valuations.NonarchimedeanAbsoluteValue
      (Rat.AbsoluteValue.padic p) := by
  apply LubinTate.Valuations.nonarchimedean_of_strong_triangle
  intro x y
  change
    ((padicNorm p (x + y) : ℚ) : ℝ) ≤
      max ((padicNorm p x : ℚ) : ℝ) ((padicNorm p y : ℚ) : ℝ)
  exact_mod_cast padicNorm.nonarchimedean

end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.LocalizationRamificationGroups
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Localization of inertia and ramification groups

This file packages the decomposition-group equivalence of the localization and decomposition comparison
as equivalences of the valuation-subring decomposition, inertia, and
ramification groups.  The difficult global-to-local implications use density
of `L` in the algebraic localization, proved in
`RamificationTheory.HilbertRamification.LocalizationDensity`.
-/

noncomputable section

universe u v

namespace HilbertRamification

open AlgebraicNumberTheory.Valuations
open scoped Pointwise

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [IsGalois K L]

section

variable (vK : AbsoluteValue K ℝ) (hvK : vK.IsNontrivial)
  (w : AbsoluteValueExtension vK L)
  (hw : LubinTate.Valuations.NonarchimedeanAbsoluteValue w.1)

local instance irCompletionBaseAlgebra : Algebra K w.1.Completion :=
  AbsoluteValue.extensionCompletionAlgebra (K := K) w.1

local instance irCompletionBaseSMul : SMul K w.1.Completion :=
  (AbsoluteValue.extensionCompletionAlgebra (K := K) w.1).toSMul

local instance irCompletionAlgebra : Algebra vK.Completion w.1.Completion :=
  AbsoluteValue.completionAlgebra vK w.1 w.2

/-- The algebraic localization `L K_v` occurring in the localization and decomposition comparison. -/
abbrev localizationRamificationGroups_localization :
    IntermediateField vK.Completion w.1.Completion :=
  AbsoluteValue.algebraicLocalization vK w.1 w.2

/-- The valuation subring of `L` defined by `w`. -/
abbrev absoluteValueExtensionValuationSubring :
    _root_.ValuationSubring L :=
  absoluteValueValuationSubring w.1 hw

/-- The valuation subring of the algebraic localization defined by the
extended absolute value. -/
abbrev algebraicLocalizationValuationSubring :
    _root_.ValuationSubring (localizationRamificationGroups_localization vK w) :=
  absoluteValueValuationSubring
    (AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2)
    (algebraicLocalizationDensity_localization_nonarchimedean vK w hw)

include hvK

omit [IsGalois K L] in
 theorem mem_extensionValuationSubring_smul
    (sigma : absoluteValueDecompositionGroup K w.1) :
    (sigma : L ≃ₐ[K] L) •
        absoluteValueExtensionValuationSubring vK w hw =
      absoluteValueExtensionValuationSubring vK w hw := by
  ext x
  rw [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    mem_absoluteValueValuationSubring_iff,
    mem_absoluteValueValuationSubring_iff]
  have h := absoluteValueDecompositionGroup_preserves_absoluteValue
    vK hvK w sigma ((sigma : L ≃ₐ[K] L)⁻¹ x)
  calc
    w.1 ((sigma : L ≃ₐ[K] L)⁻¹ x) ≤ 1 ↔
        w.1 ((sigma : L ≃ₐ[K] L)
          ((sigma : L ≃ₐ[K] L)⁻¹ x)) ≤ 1 := by rw [h]
    _ ↔ w.1 x ≤ 1 := by simp

/-- The chosen-valuation decomposition group is the valuation-subring decomposition
group attached to the same absolute value. -/
def localizationRamificationGroups_absoluteValueDecompositionGroupEquiv :
    absoluteValueDecompositionGroup K w.1 ≃*
      RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
        (absoluteValueExtensionValuationSubring vK w hw) where
  toFun sigma :=
    ⟨(sigma : L ≃ₐ[K] L),
      mem_extensionValuationSubring_smul vK (hvK := hvK) w hw sigma⟩
  invFun sigma := by
    refine ⟨(sigma : L ≃ₐ[K] L), ?_⟩
    intro x
    rw [← algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one w.1 hw,
      ← algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one w.1 hw]
    rw [_root_.ValuationSubring.mem_nonunits_iff_or,
      _root_.ValuationSubring.mem_nonunits_iff_or]
    have hmem (y : L) :
        (sigma : L ≃ₐ[K] L) y ∈
            absoluteValueExtensionValuationSubring vK w hw ↔
          y ∈ absoluteValueExtensionValuationSubring vK w hw := by
      have h := congrArg
        (fun A : _root_.ValuationSubring L ↦
          (sigma : L ≃ₐ[K] L) y ∈ A) sigma.property
      have h' :
          (y ∈ absoluteValueExtensionValuationSubring vK w hw) =
            ((sigma : L ≃ₐ[K] L) y ∈
              absoluteValueExtensionValuationSubring vK w hw) := by
        simpa [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
          AlgEquiv.smul_def] using h
      exact Eq.to_iff h'.symm
    have hinv :
        ((sigma : L ≃ₐ[K] L) x)⁻¹ ∈
            absoluteValueExtensionValuationSubring vK w hw ↔
          x⁻¹ ∈ absoluteValueExtensionValuationSubring vK w hw := by
      simpa only [map_inv₀] using hmem x⁻¹
    constructor
    · rintro (hzero | hnot)
      · exact Or.inl ((sigma : L ≃ₐ[K] L).injective (by simpa using hzero))
      · exact Or.inr (fun hx ↦ hnot (hinv.mpr hx))
    · rintro (hzero | hnot)
      · subst x
        exact Or.inl (map_zero (sigma : L ≃ₐ[K] L))
      · exact Or.inr (fun hx ↦ hnot (hinv.mp hx))
  left_inv sigma := by
    apply Subtype.ext
    rfl
  right_inv sigma := by
    apply Subtype.ext
    rfl
  map_mul' sigma tau := by
    apply Subtype.ext
    rfl

 theorem local_mem_localizationValuationSubring_smul
    (tau : localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
      localizationRamificationGroups_localization vK w) :
    tau • algebraicLocalizationValuationSubring vK w hw =
      algebraicLocalizationValuationSubring vK w hw := by
  ext z
  rw [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    mem_absoluteValueValuationSubring_iff,
    mem_absoluteValueValuationSubring_iff]
  have h := localizationAbsoluteValue_algEquiv vK hvK w tau (tau⁻¹ z)
  calc
    AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 (tau⁻¹ z) ≤ 1 ↔
        AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (tau (tau⁻¹ z)) ≤ 1 := by rw [h]
    _ ↔ AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2 z ≤ 1 := by simp

/-- Every automorphism of the localization over `K_v` belongs to its
valuation-subring decomposition group. -/
def localizationRamificationGroups_localDecompositionGroupEquiv :
    (localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
      localizationRamificationGroups_localization vK w) ≃*
      RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
        (algebraicLocalizationValuationSubring vK w hw) where
  toFun tau :=
    ⟨tau, local_mem_localizationValuationSubring_smul
      vK (hvK := hvK) w hw tau⟩
  invFun tau := tau
  left_inv tau := rfl
  right_inv tau := by
    apply Subtype.ext
    rfl
  map_mul' sigma tau := by
    apply Subtype.ext
    rfl

/-- The localization and decomposition comparison for valuation-subring decomposition groups. -/
def localizationRamificationGroups_valuationDecompositionGroupEquiv :
    RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
        (absoluteValueExtensionValuationSubring vK w hw) ≃*
      RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
        (algebraicLocalizationValuationSubring vK w hw) :=
  (localizationRamificationGroups_absoluteValueDecompositionGroupEquiv
      vK (hvK := hvK) w hw).symm.trans
    ((decompositionGroupEquivAlgebraicLocalizationAut vK hvK w).trans
      (localizationRamificationGroups_localDecompositionGroupEquiv
        vK (hvK := hvK) w hw))

@[simp] theorem localizationRamificationGroups_valuationDecompositionGroupEquiv_toLocalization
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
      (absoluteValueExtensionValuationSubring vK w hw))
    (x : L) :
    (((localizationRamificationGroups_valuationDecompositionGroupEquiv
        vK (hvK := hvK) w hw sigma :
        RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
          (algebraicLocalizationValuationSubring vK w hw)) :
        localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
          localizationRamificationGroups_localization vK w)
      (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((sigma : L ≃ₐ[K] L) x) := by
  exact localizationRamificationGroups_decompositionGroupEquiv_toLocalization
    vK hvK w
    ((localizationRamificationGroups_absoluteValueDecompositionGroupEquiv
      vK (hvK := hvK) w hw).symm sigma) x

/-- The decomposition-group equivalence carries inertia precisely to
inertia.  The global-to-local implication is the residue-density argument;
the converse is restriction along `L → L K_v`. -/
theorem localizationRamificationGroups_valuationDecompositionGroupEquiv_mem_inertia_iff
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
      (absoluteValueExtensionValuationSubring vK w hw)) :
    localizationRamificationGroups_valuationDecompositionGroupEquiv
        vK (hvK := hvK) w hw sigma ∈
        RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
          (algebraicLocalizationValuationSubring vK w hw) ↔
      sigma ∈ RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
        (absoluteValueExtensionValuationSubring vK w hw) := by
  constructor
  · intro hsigma
    rw [ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits]
    intro x
    rw [algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one]
    let xLocal : algebraicLocalizationValuationSubring vK w hw :=
      ⟨AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 (x : L), by
        rw [mem_absoluteValueValuationSubring_iff,
          AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization]
        exact
          (mem_absoluteValueValuationSubring_iff
            w.1 hw (x : L)).mp x.property⟩
    have hlocalNonunit :=
      (ValuationSubring.mem_inertiaGroup_iff_sub_mem_nonunits
        (algebraicLocalizationValuationSubring vK w hw)
        (localizationRamificationGroups_valuationDecompositionGroupEquiv
          vK (hvK := hvK) w hw sigma)).mp hsigma xLocal
    have hlocal :
        AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (((localizationRamificationGroups_valuationDecompositionGroupEquiv
              vK (hvK := hvK) w hw sigma :
                RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
                  (algebraicLocalizationValuationSubring vK w hw)) :
              localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
                localizationRamificationGroups_localization vK w)
            (xLocal : localizationRamificationGroups_localization vK w) -
              (xLocal : localizationRamificationGroups_localization vK w)) < 1 :=
      (algebraicLocalizationDensity_mem_nonunits_iff_abs_lt_one
        (AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2)
        (algebraicLocalizationDensity_localization_nonarchimedean vK w hw) _).mp hlocalNonunit
    calc
      w.1 (((sigma : L ≃ₐ[K] L) (x : L)) - (x : L)) =
          AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
            (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
              (((sigma : L ≃ₐ[K] L) (x : L)) - (x : L))) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _).symm
      _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (((localizationRamificationGroups_valuationDecompositionGroupEquiv
              vK (hvK := hvK) w hw sigma :
                RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
                  (algebraicLocalizationValuationSubring vK w hw)) :
              localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
                localizationRamificationGroups_localization vK w)
            (xLocal : localizationRamificationGroups_localization vK w) -
              (xLocal : localizationRamificationGroups_localization vK w)) := by
        congr 1
        rw [map_sub,
          localizationRamificationGroups_valuationDecompositionGroupEquiv_toLocalization]
      _ < 1 := hlocal
  · intro hsigma
    apply algebraicLocalizationDensity_localization_mem_inertia_of_commutes vK w hvK hw
      (localizationRamificationGroups_valuationDecompositionGroupEquiv
        vK (hvK := hvK) w hw sigma) sigma
    · intro x
      exact localizationRamificationGroups_valuationDecompositionGroupEquiv_toLocalization
        vK hvK w hw sigma x
    · exact hsigma

/-- The localization and decomposition comparison for inertia groups. -/
def inertiaGroupEquivAlgebraicLocalization :
    RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
        (absoluteValueExtensionValuationSubring vK w hw) ≃*
      RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
        (algebraicLocalizationValuationSubring vK w hw) where
  toFun sigma :=
    ⟨localizationRamificationGroups_valuationDecompositionGroupEquiv
        vK (hvK := hvK) w hw sigma,
      (localizationRamificationGroups_valuationDecompositionGroupEquiv_mem_inertia_iff
        vK hvK w hw sigma).mpr sigma.property⟩
  invFun tau := by
    let sigma := (localizationRamificationGroups_valuationDecompositionGroupEquiv
      vK (hvK := hvK) w hw).symm
        (tau : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
          (algebraicLocalizationValuationSubring vK w hw))
    refine ⟨sigma, ?_⟩
    apply (localizationRamificationGroups_valuationDecompositionGroupEquiv_mem_inertia_iff
      vK hvK w hw sigma).mp
    simp [sigma, tau.property]
  left_inv sigma := by
    apply Subtype.ext
    exact (localizationRamificationGroups_valuationDecompositionGroupEquiv
      vK (hvK := hvK) w hw).symm_apply_apply sigma
  right_inv tau := by
    apply Subtype.ext
    exact (localizationRamificationGroups_valuationDecompositionGroupEquiv
      vK (hvK := hvK) w hw).apply_symm_apply tau
  map_mul' sigma tau := by
    apply Subtype.ext
    exact map_mul (localizationRamificationGroups_valuationDecompositionGroupEquiv
      vK (hvK := hvK) w hw)
        (sigma : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
          (absoluteValueExtensionValuationSubring vK w hw))
        (tau : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
          (absoluteValueExtensionValuationSubring vK w hw))

@[simp] theorem localizationRamificationGroups_inertiaGroupEquiv_toLocalization
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
      (absoluteValueExtensionValuationSubring vK w hw))
    (x : L) :
    ((((inertiaGroupEquivAlgebraicLocalization vK hvK w hw sigma :
          RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
            (algebraicLocalizationValuationSubring vK w hw)) :
          RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
            (algebraicLocalizationValuationSubring vK w hw)) :
          localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
            localizationRamificationGroups_localization vK w)
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        (((sigma : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
          (absoluteValueExtensionValuationSubring vK w hw)) :
            L ≃ₐ[K] L) x) :=
  localizationRamificationGroups_valuationDecompositionGroupEquiv_toLocalization
    vK hvK w hw sigma x

/-- The inertia-group equivalence carries ramification precisely to
ramification.  The global-to-local implication uses density modulo principal
units; the converse follows by restricting unit quotients. -/
theorem localizationRamificationGroups_inertiaGroupEquiv_mem_ramification_iff
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
      (absoluteValueExtensionValuationSubring vK w hw)) :
    inertiaGroupEquivAlgebraicLocalization vK hvK w hw sigma ∈
        RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup vK.Completion
          (algebraicLocalizationValuationSubring vK w hw) ↔
      sigma ∈ RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup K
        (absoluteValueExtensionValuationSubring vK w hw) := by
  constructor
  · intro hsigma
    rw [RamificationTheory.HilbertRamification.ValuationSubring.mem_ramificationGroup_iff]
    intro x
    rw [algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one]
    let j : L →+* localizationRamificationGroups_localization vK w :=
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
    let xLocal : (localizationRamificationGroups_localization vK w)ˣ := Units.map j x
    let sigmaGlobal : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
        (absoluteValueExtensionValuationSubring vK w hw) := sigma
    let sigmaLocal : RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
        (algebraicLocalizationValuationSubring vK w hw) :=
      inertiaGroupEquivAlgebraicLocalization vK hvK w hw sigma
    have hquotient :
        Units.map j
            (RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient K
              (absoluteValueExtensionValuationSubring vK w hw)
              sigmaGlobal x) =
          RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion
            (algebraicLocalizationValuationSubring vK w hw)
            sigmaLocal xLocal := by
      ext
      simp [RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient, sigmaGlobal,
        sigmaLocal, xLocal, j,
        localizationRamificationGroups_inertiaGroupEquiv_toLocalization]
    have hlocalPrincipal :=
      (RamificationTheory.HilbertRamification.ValuationSubring.mem_ramificationGroup_iff vK.Completion
        (algebraicLocalizationValuationSubring vK w hw)
        (inertiaGroupEquivAlgebraicLocalization vK hvK w hw sigma)).mp
          hsigma xLocal
    have hlocal :
        AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (((RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion
              (algebraicLocalizationValuationSubring vK w hw)
              sigmaLocal xLocal :
                (localizationRamificationGroups_localization vK w)ˣ) :
              localizationRamificationGroups_localization vK w) - 1) < 1 :=
      (algebraicLocalizationDensity_mem_principalUnitGroup_iff_abs_lt_one
        (AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2)
        (algebraicLocalizationDensity_localization_nonarchimedean vK w hw) _).mp
          hlocalPrincipal
    calc
      w.1 (((RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient K
          (absoluteValueExtensionValuationSubring vK w hw)
          sigmaGlobal x : Lˣ) : L) - 1) =
        AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (j (((RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient K
            (absoluteValueExtensionValuationSubring vK w hw)
            sigmaGlobal x : Lˣ) : L) - 1)) :=
        (AbsoluteValue.algebraicLocalizationAbsoluteValue_toAlgebraicLocalization vK w.1 w.2 _).symm
      _ = AbsoluteValue.algebraicLocalizationAbsoluteValue vK w.1 w.2
          (((RamificationTheory.HilbertRamification.ValuationSubring.automorphismUnitQuotient vK.Completion
              (algebraicLocalizationValuationSubring vK w hw)
              sigmaLocal xLocal :
                (localizationRamificationGroups_localization vK w)ˣ) :
              localizationRamificationGroups_localization vK w) - 1) := by
        congr 1
        rw [← hquotient]
        simp [j]
      _ < 1 := hlocal
  · intro hsigma
    apply algebraicLocalizationDensity_localization_mem_ramification_of_commutes
      vK w hvK hw
      (inertiaGroupEquivAlgebraicLocalization vK hvK w hw sigma) sigma
    · intro x
      exact localizationRamificationGroups_inertiaGroupEquiv_toLocalization
        vK hvK w hw sigma x
    · exact hsigma

/-- The localization and decomposition comparison for ramification groups. -/
def localizationRamificationGroups_ramificationGroupEquiv :
    RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup K
        (absoluteValueExtensionValuationSubring vK w hw) ≃*
      RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup vK.Completion
        (algebraicLocalizationValuationSubring vK w hw) where
  toFun sigma :=
    ⟨inertiaGroupEquivAlgebraicLocalization vK hvK w hw sigma,
      (localizationRamificationGroups_inertiaGroupEquiv_mem_ramification_iff
        vK hvK w hw sigma).mpr sigma.property⟩
  invFun tau := by
    let sigma := (inertiaGroupEquivAlgebraicLocalization vK hvK w hw).symm
      (tau : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
        (algebraicLocalizationValuationSubring vK w hw))
    refine ⟨sigma, ?_⟩
    apply (localizationRamificationGroups_inertiaGroupEquiv_mem_ramification_iff
      vK hvK w hw sigma).mp
    simp [sigma, tau.property]
  left_inv sigma := by
    apply Subtype.ext
    exact (inertiaGroupEquivAlgebraicLocalization
      vK hvK w hw).symm_apply_apply sigma
  right_inv tau := by
    apply Subtype.ext
    exact (inertiaGroupEquivAlgebraicLocalization
      vK hvK w hw).apply_symm_apply tau
  map_mul' sigma tau := by
    apply Subtype.ext
    exact map_mul (inertiaGroupEquivAlgebraicLocalization vK hvK w hw)
      (sigma : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
        (absoluteValueExtensionValuationSubring vK w hw))
      (tau : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
        (absoluteValueExtensionValuationSubring vK w hw))

@[simp] theorem localizationRamificationGroups_ramificationGroupEquiv_toLocalization
    (sigma : RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup K
      (absoluteValueExtensionValuationSubring vK w hw))
    (x : L) :
    ((show localizationRamificationGroups_localization vK w ≃ₐ[vK.Completion]
          localizationRamificationGroups_localization vK w from
        (((localizationRamificationGroups_ramificationGroupEquiv vK hvK w hw sigma :
            RamificationTheory.HilbertRamification.ValuationSubring.ramificationGroup vK.Completion
              (algebraicLocalizationValuationSubring vK w hw)) :
            RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup vK.Completion
              (algebraicLocalizationValuationSubring vK w hw)) :
            RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup vK.Completion
              (algebraicLocalizationValuationSubring vK w hw)))
        (AbsoluteValue.toAlgebraicLocalization vK w.1 w.2 x)) =
      AbsoluteValue.toAlgebraicLocalization vK w.1 w.2
        ((show L ≃ₐ[K] L from
          ((sigma : RamificationTheory.HilbertRamification.ValuationSubring.inertiaGroup K
            (absoluteValueExtensionValuationSubring vK w hw)) :
            RamificationTheory.HilbertRamification.ValuationSubring.decompositionGroup K
              (absoluteValueExtensionValuationSubring vK w hw))) x) :=
  localizationRamificationGroups_inertiaGroupEquiv_toLocalization
    vK hvK w hw sigma x

end

end HilbertRamification

end

end

-- Begin source: ValuedFieldTheory.Ramification.ClosedSubgroups
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace RamificationTheory

/-!
# finite Galois ramification theory: closed canonical subgroups

The paragraph following the decomposition and inertia subgroup definitions observes that the
decomposition, inertia, and ramification groups are closed in the Krull topology, also for an
infinite Galois extension. Each failure is witnessed by one field element, hence persists on a
coset of the open subgroup fixing the finite simple extension generated by that element.
-/

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring

open scoped Pointwise Topology

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
variable [Algebra.IsAlgebraic K L]

omit [Algebra.IsAlgebraic K L] in
private theorem mem_decompositionGroup_iff_apply_mem
    (A : _root_.ValuationSubring L) (sigma : L ≃ₐ[K] L) :
    sigma ∈ decompositionGroup K A ↔
      ∀ x : L, sigma x ∈ A ↔ x ∈ A := by
  change sigma • A = A ↔ _
  constructor
  · intro hsigma x
    have hmem := congrArg (fun B : _root_.ValuationSubring L => sigma x ∈ B) hsigma
    change (sigma x ∈ sigma • A) = (sigma x ∈ A) at hmem
    rw [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at hmem
    change (sigma⁻¹ (sigma x) ∈ A) = (sigma x ∈ A) at hmem
    have hinv : sigma⁻¹ (sigma x) = x := by simp
    rw [hinv] at hmem
    exact hmem.symm.to_iff
  · intro hsigma
    ext x
    rw [_root_.ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    simpa using (hsigma (sigma⁻¹ x)).symm

/-- The valuation-subring decomposition group is closed in the Krull
topology. -/
theorem decompositionGroup_isClosed
    (A : _root_.ValuationSubring L) :
    IsClosed (decompositionGroup K A : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun sigma hsigma => by
    rw [Set.mem_compl_iff, SetLike.mem_coe,
      mem_decompositionGroup_iff_apply_mem] at hsigma
    rcases Classical.not_forall.mp hsigma with ⟨x, hx⟩
    let E : IntermediateField K L := IntermediateField.adjoin K {x}
    let : FiniteDimensional K E :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsIntegral.isIntegral x)
    apply mem_nhds_iff.mpr
    refine ⟨sigma • (E.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_, ?_, ?_⟩
    · intro tau htau
      rcases Set.mem_smul_set.mp htau with ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe,
        mem_decompositionGroup_iff_apply_mem]
      intro hmem
      apply hx
      have hgx : g x = x :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg x
          (IntermediateField.subset_adjoin (F := K) (S := {x}) (by simp))
      simpa [AlgEquiv.mul_apply, hgx] using hmem x
    · exact E.fixingSubgroup_isOpen.smul sigma
    · exact ⟨1, E.fixingSubgroup.one_mem, by simp⟩

/-- The copy of inertia in the ambient Galois group is closed in the Krull
topology. -/
theorem inertiaGroupInAut_isClosed
    (A : _root_.ValuationSubring L) :
    IsClosed (inertiaGroupInAut K A : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun sigma hsigma => by
    rw [Set.mem_compl_iff, SetLike.mem_coe] at hsigma
    by_cases hD : sigma ∈ decompositionGroup K A
    · let delta : decompositionGroup K A := ⟨sigma, hD⟩
      have hdelta : delta ∉ inertiaGroup K A := by
        intro hI
        exact hsigma ⟨delta, hI, rfl⟩
      have haction : residueAction K A delta ≠ 1 := by
        simpa [← residueAction_ker (K := K) A, MonoidHom.mem_ker] using hdelta
      obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp haction
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      let E : IntermediateField K L := IntermediateField.adjoin K {(x : L)}
      let : FiniteDimensional K E :=
        IntermediateField.adjoin.finiteDimensional
          (Algebra.IsIntegral.isIntegral (x : L))
      apply mem_nhds_iff.mpr
      refine ⟨sigma • (E.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_,
        E.fixingSubgroup_isOpen.smul sigma,
        ⟨1, E.fixingSubgroup.one_mem, by simp⟩⟩
      rintro tau ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe]
      rintro ⟨i, hi, hitau⟩
      have hgx : g (x : L) = (x : L) :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (x : L)
          (IntermediateField.subset_adjoin (F := K) (S := {(x : L)}) (by simp))
      have hiAction : residueAction K A (i : decompositionGroup K A) = 1 := by
        exact MonoidHom.mem_ker.mp
          ((residueAction_ker (K := K) A).symm ▸ hi)
      apply hy
      have happ := DFunLike.congr_fun hiAction (IsLocalRing.residue A x)
      change i • IsLocalRing.residue A x = IsLocalRing.residue A x at happ
      change delta • IsLocalRing.residue A x = IsLocalRing.residue A x
      have heq := DFunLike.congr_fun hitau (x : L)
      have hsmul : i • x = delta • x := by
        apply Subtype.ext
        change
          (((i : decompositionGroup K A) : L ≃ₐ[K] L) (x : L)) =
            ((delta : L ≃ₐ[K] L) (x : L))
        simpa [AlgEquiv.mul_apply, hgx] using heq
      change
        IsLocalRing.residue A (delta • x) = IsLocalRing.residue A x
      rw [← hsmul]
      exact happ
    · apply mem_nhds_iff.mpr
      refine ⟨(decompositionGroup K A : Set (L ≃ₐ[K] L))ᶜ, ?_,
        isOpen_compl_iff.mpr (decompositionGroup_isClosed K A), ?_⟩
      · intro tau htau
        rw [Set.mem_compl_iff, SetLike.mem_coe] at htau ⊢
        rintro ⟨i, _hi, rfl⟩
        exact htau (i : decompositionGroup K A).property
      · simpa only [Set.mem_compl_iff, SetLike.mem_coe] using hD

/-- The copy of the ramification group in the ambient Galois group is closed
in the Krull topology. -/
theorem ramificationGroupInAut_isClosed
    (A : _root_.ValuationSubring L) :
    IsClosed (ramificationGroupInAut K A : Set (L ≃ₐ[K] L)) where
  isOpen_compl := isOpen_iff_mem_nhds.mpr fun sigma hsigma => by
    rw [Set.mem_compl_iff, SetLike.mem_coe] at hsigma
    by_cases hI : sigma ∈ inertiaGroupInAut K A
    · rcases hI with ⟨delta, hdeltaI, hdelta⟩
      subst sigma
      let i : inertiaGroup K A := ⟨delta, hdeltaI⟩
      have hiR : i ∉ ramificationGroup K A := by
        intro hR
        exact hsigma ⟨i, hR, rfl⟩
      rw [mem_ramificationGroup_iff] at hiR
      rcases Classical.not_forall.mp hiR with ⟨x, hx⟩
      let E : IntermediateField K L := IntermediateField.adjoin K {(x : L)}
      let : FiniteDimensional K E :=
        IntermediateField.adjoin.finiteDimensional
          (Algebra.IsIntegral.isIntegral (x : L))
      apply mem_nhds_iff.mpr
      refine ⟨((delta : L ≃ₐ[K] L) •
          (E.fixingSubgroup : Set (L ≃ₐ[K] L))), ?_,
        E.fixingSubgroup_isOpen.smul _,
        ⟨1, E.fixingSubgroup.one_mem, by simp⟩⟩
      rintro tau ⟨g, hg, rfl⟩
      rw [Set.mem_compl_iff, SetLike.mem_coe]
      rintro ⟨j, hjR, hjtau⟩
      have hgx : g (x : L) = (x : L) :=
        (IntermediateField.mem_fixingSubgroup_iff E g).mp hg (x : L)
          (IntermediateField.subset_adjoin (F := K) (S := {(x : L)}) (by simp))
      apply hx
      have hjx := (mem_ramificationGroup_iff (K := K) A j).mp hjR x
      have heq := DFunLike.congr_fun hjtau (x : L)
      have hquot :
          automorphismUnitQuotient K A (i : decompositionGroup K A) x =
            automorphismUnitQuotient K A (j : decompositionGroup K A) x := by
        have hmap :
            Units.mapEquiv
                (((i : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x =
              Units.mapEquiv
                (((j : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x := by
          apply Units.ext
          simpa [AlgEquiv.mul_apply, hgx] using heq.symm
        unfold automorphismUnitQuotient
        rw [hmap]
      rw [hquot]
      exact hjx
    · apply mem_nhds_iff.mpr
      refine ⟨(inertiaGroupInAut K A : Set (L ≃ₐ[K] L))ᶜ, ?_,
        isOpen_compl_iff.mpr (inertiaGroupInAut_isClosed K A), ?_⟩
      · intro tau htau
        rw [Set.mem_compl_iff, SetLike.mem_coe] at htau ⊢
        rintro ⟨i, _hi, rfl⟩
        exact htau ⟨(i : inertiaGroup K A), i.property, rfl⟩
      · simpa only [Set.mem_compl_iff, SetLike.mem_coe] using hI

/-- Infinite Galois correspondence for the inertia field. -/
theorem inertiaField_fixingSubgroup_eq
    [IsGalois K L] (A : _root_.ValuationSubring L) :
    (inertiaField K A).fixingSubgroup = inertiaGroupInAut K A := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) :=
    ⟨inertiaGroupInAut K A, inertiaGroupInAut_isClosed K A⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

/-- Infinite Galois correspondence for the ramification field. -/
theorem ramificationField_fixingSubgroup_eq
    [IsGalois K L] (A : _root_.ValuationSubring L) :
    (ramificationField K A).fixingSubgroup = ramificationGroupInAut K A := by
  let H : ClosedSubgroup (L ≃ₐ[K] L) :=
    ⟨ramificationGroupInAut K A, ramificationGroupInAut_isClosed K A⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end

-- Begin source: ValuedFieldTheory.Ramification.HilbertRamification.CharacterMap
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

namespace RamificationTheory

/-!
# Hilbert ramification theory: character-map source

This file records the source lemmas for the canonical map
`I_w -> Hom(Delta / Gamma, lambda*)` in prime-decomposition theory.  We do not
package the final value-group quotient here.  Instead, we prove the pieces
which make the formula

`x ↦ (σ x / x) mod U^1`

independent of the unit and base-unit choices used to represent a value class,
and we identify the ramification group as the subgroup on which all these
classes are trivial.
-/

noncomputable section

universe u v

namespace HilbertRamification
namespace ValuationSubring


variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- The unit quotient is multiplicative in the unit argument. -/
theorem automorphismUnitQuotient_mul_arg
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A)
    (x y : Lˣ) :
    automorphismUnitQuotient K A σ (x * y) =
      automorphismUnitQuotient K A σ x *
        automorphismUnitQuotient K A σ y := by
  ext
  simp [automorphismUnitQuotient, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm]

/-- The unit quotient is trivial on the unit `1`. -/
theorem automorphismUnitQuotient_one_arg
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) :
    automorphismUnitQuotient K A σ 1 = 1 := by
  ext
  simp [automorphismUnitQuotient]

/-- A `K`-unit contributes trivially to the unit quotient. -/
theorem automorphismUnitQuotient_algebraMapUnit
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) (a : Kˣ) :
    automorphismUnitQuotient K A σ
        (Units.map (algebraMap K L).toMonoidHom a) = 1 := by
  ext
  simp [automorphismUnitQuotient]

/-- Prime-decomposition statement:
an inertia element sends valuation-ring units to the same residue class, hence
its unit quotient on such a unit is principal. -/
theorem inertia_automorphismUnitQuotient_mem_principalUnitGroup_of_mem_unitGroup
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    {u : Lˣ} (hu : u ∈ A.unitGroup) :
    automorphismUnitQuotient K A (σ : decompositionGroup K A) u ∈
      A.principalUnitGroup := by
  let uA : A.unitGroup := ⟨u, hu⟩
  let eA : A ≃+* A :=
    MulSemiringAction.toRingEquiv
      (decompositionGroup K A) A (σ : decompositionGroup K A)
  let qA : A.unitGroup :=
    A.unitGroupMulEquiv.symm
      (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA) /
        A.unitGroupMulEquiv uA)
  have hres :
      Units.map (IsLocalRing.residue A).toMonoidHom
          (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA)) =
        Units.map (IsLocalRing.residue A).toMonoidHom
          (A.unitGroupMulEquiv uA) := by
    ext
    change
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv
            (decompositionGroup K A) A (σ : decompositionGroup K A)
              (A.unitGroupMulEquiv uA : A)) =
        IsLocalRing.residue A (A.unitGroupMulEquiv uA : A)
    calc
      IsLocalRing.residue A
          (MulSemiringAction.toRingEquiv
            (decompositionGroup K A) A (σ : decompositionGroup K A)
              (A.unitGroupMulEquiv uA : A)) =
          (σ : decompositionGroup K A) •
            IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) := by
        change
          IsLocalRing.residue A
              ((σ : decompositionGroup K A) •
                (A.unitGroupMulEquiv uA : A)) =
            (σ : decompositionGroup K A) •
              IsLocalRing.residue A (A.unitGroupMulEquiv uA : A)
        exact
          IsLocalRing.ResidueField.residue_smul
            (R := A) (G := decompositionGroup K A)
            (σ : decompositionGroup K A) (A.unitGroupMulEquiv uA : A)
      _ = IsLocalRing.residue A (A.unitGroupMulEquiv uA : A) := by
        have hσ :
            residueAction K A (σ : decompositionGroup K A) = 1 :=
          MonoidHom.mem_ker.mp σ.property
        change
          (residueAction K A (σ : decompositionGroup K A))
              (IsLocalRing.residue A (A.unitGroupMulEquiv uA : A)) =
            IsLocalRing.residue A (A.unitGroupMulEquiv uA : A)
        rw [hσ]
        rfl
  have hq : (qA : Lˣ) ∈ A.principalUnitGroup := by
    rw [A.coe_mem_principalUnitGroup_iff (x := qA)]
    rw [MonoidHom.mem_ker]
    change
      Units.map (IsLocalRing.residue A).toMonoidHom
          (Units.mapEquiv eA.toMulEquiv (A.unitGroupMulEquiv uA) /
            A.unitGroupMulEquiv uA) = 1
    rw [map_div, hres]
    simp only [div_eq_mul_inv, mul_inv_cancel]
  have hq_coe :
      (qA : Lˣ) =
        automorphismUnitQuotient K A (σ : decompositionGroup K A) u := by
    ext
    rfl
  rw [← hq_coe]
  exact hq

/-- Prime-decomposition statement:
for `σ ∈ I_w`, the class of `σ x / x` modulo principal units.  This is the
raw class from which the character `χ_σ` is assembled after quotienting the
value group. -/
abbrev inertiaUnitQuotientClass
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (x : Lˣ) :
    Lˣ ⧸ A.principalUnitGroup :=
  QuotientGroup.mk
    (automorphismUnitQuotient K A (σ : decompositionGroup K A) x)

/-- States the theorem `inertiaUnitQuotientClass_eq_one_iff`. -/
@[simp] theorem inertiaUnitQuotientClass_eq_one_iff
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (x : Lˣ) :
    inertiaUnitQuotientClass K A σ x = 1 ↔
      automorphismUnitQuotient K A (σ : decompositionGroup K A) x ∈
        A.principalUnitGroup :=
  QuotientGroup.eq_one_iff _

/-- Multiplying the representative by a valuation-ring unit does not change
the class of `σ x / x` modulo principal units. -/
theorem inertiaUnitQuotientClass_mul_right_unit
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    (x u : Lˣ) (hu : u ∈ A.unitGroup) :
    inertiaUnitQuotientClass K A σ (x * u) =
      inertiaUnitQuotientClass K A σ x := by
  have hquot :
      automorphismUnitQuotient K A (σ : decompositionGroup K A) (x * u) =
        automorphismUnitQuotient K A (σ : decompositionGroup K A) x *
          automorphismUnitQuotient K A (σ : decompositionGroup K A) u :=
    automorphismUnitQuotient_mul_arg (K := K) A
      (σ : decompositionGroup K A) x u
  have hu' :
      automorphismUnitQuotient K A (σ : decompositionGroup K A) u ∈
        A.principalUnitGroup :=
    inertia_automorphismUnitQuotient_mem_principalUnitGroup_of_mem_unitGroup
      (K := K) A σ hu
  show
    (QuotientGroup.mk
        (automorphismUnitQuotient K A (σ : decompositionGroup K A) (x * u)) :
      Lˣ ⧸ A.principalUnitGroup) =
      QuotientGroup.mk
        (automorphismUnitQuotient K A (σ : decompositionGroup K A) x)
  rw [hquot]
  exact QuotientGroup.mk_mul_of_mem
    (automorphismUnitQuotient K A (σ : decompositionGroup K A) x) hu'

/-- Valuation-ring units map to the trivial raw class. -/
theorem inertiaUnitQuotientClass_eq_one_of_mem_unitGroup
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    {u : Lˣ} (hu : u ∈ A.unitGroup) :
    inertiaUnitQuotientClass K A σ u = 1 :=
  (inertiaUnitQuotientClass_eq_one_iff (K := K) A σ u).mpr
    (inertia_automorphismUnitQuotient_mem_principalUnitGroup_of_mem_unitGroup
      (K := K) A σ hu)

/-- Multiplying the representative by a base-field unit does not change the
class of `σ x / x`. -/
theorem inertiaUnitQuotientClass_mul_right_algebraMapUnit
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    (x : Lˣ) (a : Kˣ) :
    inertiaUnitQuotientClass K A σ
        (x * Units.map (algebraMap K L).toMonoidHom a) =
      inertiaUnitQuotientClass K A σ x := by
  have hquot :
      automorphismUnitQuotient K A (σ : decompositionGroup K A)
          (x * Units.map (algebraMap K L).toMonoidHom a) =
        automorphismUnitQuotient K A (σ : decompositionGroup K A) x *
          automorphismUnitQuotient K A (σ : decompositionGroup K A)
            (Units.map (algebraMap K L).toMonoidHom a) :=
    automorphismUnitQuotient_mul_arg (K := K) A
      (σ : decompositionGroup K A) x
      (Units.map (algebraMap K L).toMonoidHom a)
  have ha :
      automorphismUnitQuotient K A (σ : decompositionGroup K A)
          (Units.map (algebraMap K L).toMonoidHom a) = 1 :=
    automorphismUnitQuotient_algebraMapUnit (K := K) A
      (σ : decompositionGroup K A) a
  show
    (QuotientGroup.mk
        (automorphismUnitQuotient K A (σ : decompositionGroup K A)
          (x * Units.map (algebraMap K L).toMonoidHom a)) :
      Lˣ ⧸ A.principalUnitGroup) =
      QuotientGroup.mk
        (automorphismUnitQuotient K A (σ : decompositionGroup K A) x)
  rw [hquot, ha, mul_one]

/-- Prime-decomposition statement:
the residue-unit class is unchanged when a representative is multiplied by a
base-field unit and then by a valuation-ring unit. -/
theorem inertiaUnitQuotientClass_mul_right_algebraMapUnit_mul_unit
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    (x : Lˣ) (a : Kˣ) (u : Lˣ) (hu : u ∈ A.unitGroup) :
    inertiaUnitQuotientClass K A σ
        ((x * Units.map (algebraMap K L).toMonoidHom a) * u) =
      inertiaUnitQuotientClass K A σ x := by
  rw [inertiaUnitQuotientClass_mul_right_unit
      (K := K) A σ (x * Units.map (algebraMap K L).toMonoidHom a) u hu]
  exact inertiaUnitQuotientClass_mul_right_algebraMapUnit
    (K := K) A σ x a

/-- Inertia-character exactness:
`R_w` is exactly the subgroup of inertia on which all raw residue-unit classes
`[σ x / x]` are trivial. -/
theorem mem_ramificationGroup_iff_forall_inertiaUnitQuotientClass_eq_one
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    σ ∈ ramificationGroup K A ↔
      ∀ x : Lˣ, inertiaUnitQuotientClass K A σ x = 1 := by
  rw [mem_ramificationGroup_iff]
  constructor
  · intro h x
    exact (inertiaUnitQuotientClass_eq_one_iff (K := K) A σ x).mpr (h x)
  · intro h x
    exact (inertiaUnitQuotientClass_eq_one_iff (K := K) A σ x).mp (h x)

/-- The quotient map `Lˣ/U^1 -> Lˣ/Aˣ`.  It measures the remaining value
class of a raw residue-unit quotient. -/
def principalUnitQuotientToValueClass
    (A : _root_.ValuationSubring L) :
    Lˣ ⧸ A.principalUnitGroup →* Lˣ ⧸ A.unitGroup :=
  QuotientGroup.map A.principalUnitGroup A.unitGroup
    (MonoidHom.id Lˣ)
    (by
      intro x hx
      exact A.principal_units_le_units hx)

/-- States the theorem `principalUnitQuotientToValueClass_mk`. -/
@[simp] theorem principalUnitQuotientToValueClass_mk
    (A : _root_.ValuationSubring L) (x : Lˣ) :
    principalUnitQuotientToValueClass A
        (QuotientGroup.mk' A.principalUnitGroup x) =
      QuotientGroup.mk' A.unitGroup x :=
  rfl

/-- The value displacement of a decomposition-group automorphism at `x`.  It
is the class of `σ x / x` in the value-class quotient `Lˣ/Aˣ`. -/
abbrev valueDisplacementClass
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) (x : Lˣ) :
    Lˣ ⧸ A.unitGroup :=
  QuotientGroup.mk' A.unitGroup (automorphismUnitQuotient K A σ x)

/-- States the theorem `valueDisplacementClass_eq_one_iff`. -/
@[simp] theorem valueDisplacementClass_eq_one_iff
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) (x : Lˣ) :
    valueDisplacementClass K A σ x = 1 ↔
      automorphismUnitQuotient K A σ x ∈ A.unitGroup :=
  QuotientGroup.eq_one_iff _

/-- States the theorem `principalUnitQuotientToValueClass_inertiaUnitQuotientClass`. -/
@[simp] theorem principalUnitQuotientToValueClass_inertiaUnitQuotientClass
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (x : Lˣ) :
    principalUnitQuotientToValueClass A
        (inertiaUnitQuotientClass K A σ x) =
      valueDisplacementClass K A (σ : decompositionGroup K A) x :=
  rfl

/-- For fixed `σ`, value displacement is a group homomorphism on `Lˣ`. -/
def valueDisplacementHom
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) :
    Lˣ →* Lˣ ⧸ A.unitGroup where
  toFun x := valueDisplacementClass K A σ x
  map_one' := by
    rw [valueDisplacementClass_eq_one_iff,
      automorphismUnitQuotient_one_arg]
    exact A.unitGroup.one_mem
  map_mul' x y := by
    show
      QuotientGroup.mk' A.unitGroup
          (automorphismUnitQuotient K A σ (x * y)) =
        QuotientGroup.mk' A.unitGroup
            (automorphismUnitQuotient K A σ x) *
          QuotientGroup.mk' A.unitGroup
            (automorphismUnitQuotient K A σ y)
    rw [automorphismUnitQuotient_mul_arg]
    exact map_mul (QuotientGroup.mk' A.unitGroup)
      (automorphismUnitQuotient K A σ x)
      (automorphismUnitQuotient K A σ y)

/-- States the theorem `valueDisplacementHom_apply`. -/
@[simp] theorem valueDisplacementHom_apply
    (A : _root_.ValuationSubring L) (σ : decompositionGroup K A) (x : Lˣ) :
    valueDisplacementHom K A σ x =
      valueDisplacementClass K A σ x :=
  rfl

/-- Prime-decomposition statement:
every element of `R_w` has trivial value displacement.  This is the precise
boundary between the raw quotient `Lˣ/U^1` and the residue-unit target. -/
theorem valueDisplacementClass_eq_one_of_mem_ramificationGroup
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    (hσ : σ ∈ ramificationGroup K A) (x : Lˣ) :
    valueDisplacementClass K A (σ : decompositionGroup K A) x = 1 := by
  rw [valueDisplacementClass_eq_one_iff]
  exact A.principal_units_le_units
    ((mem_ramificationGroup_iff (K := K) A σ).mp hσ x)

/-- In the valuation-subring model, the inertia elements whose value
displacement is trivial.  For the chosen-valuation decomposition group
this condition is automatic; for mathlib's stabilizer of the valuation subring
it is the exact source needed to turn the raw `Lˣ/U^1` class into a residue
field unit. -/
def valueTrivialInertiaGroup
    (A : _root_.ValuationSubring L) :
    Subgroup (inertiaGroup K A) where
  carrier :=
    {σ | ∀ x : Lˣ,
      valueDisplacementClass K A (σ : decompositionGroup K A) x = 1}
  one_mem' := by
    intro x
    rw [valueDisplacementClass_eq_one_iff,
      show ((1 : inertiaGroup K A) : decompositionGroup K A) = 1 by rfl,
      automorphismUnitQuotient_one]
    exact A.unitGroup.one_mem
  mul_mem' := by
    intro σ τ hσ hτ x
    rw [valueDisplacementClass_eq_one_iff]
    rw [show
      ((σ * τ : inertiaGroup K A) : decompositionGroup K A) =
        (σ : decompositionGroup K A) * (τ : decompositionGroup K A) by rfl]
    rw [automorphismUnitQuotient_mul]
    exact A.unitGroup.mul_mem
      ((valueDisplacementClass_eq_one_iff (K := K) A
          (σ : decompositionGroup K A)
          (Units.mapEquiv (((τ : decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv)
            x)).mp
        (hσ _))
      ((valueDisplacementClass_eq_one_iff (K := K) A
          (τ : decompositionGroup K A) x).mp
        (hτ x))
  inv_mem' := by
    intro σ hσ x
    rw [valueDisplacementClass_eq_one_iff]
    let y : Lˣ :=
      (Units.mapEquiv
        ((((σ : inertiaGroup K A)⁻¹ : inertiaGroup K A) :
          decompositionGroup K A) : L ≃ₐ[K] L).toMulEquiv) x
    have hy :
        automorphismUnitQuotient K A (σ : decompositionGroup K A) y ∈
          A.unitGroup :=
      (valueDisplacementClass_eq_one_iff (K := K) A
        (σ : decompositionGroup K A) y).mp (hσ y)
    have hquot :
        automorphismUnitQuotient K A
            ((σ⁻¹ : inertiaGroup K A) : decompositionGroup K A) x =
          (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)⁻¹ := by
      ext
      simp [automorphismUnitQuotient, y, div_eq_mul_inv]
    rw [hquot]
    exact A.unitGroup.inv_mem hy

/-- The ramification group is contained in the value-trivial inertia group. -/
theorem ramificationGroup_le_valueTrivialInertiaGroup
    (A : _root_.ValuationSubring L) :
    ramificationGroup K A ≤ valueTrivialInertiaGroup K A := by
  intro σ hσ x
  exact valueDisplacementClass_eq_one_of_mem_ramificationGroup
    (K := K) A σ hσ x

/-- For a value-trivial inertia element, the quotient `σ x / x` is an actual
unit of the valuation ring. -/
def valueTrivialAutomorphismUnit
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    A.unitGroup :=
  ⟨automorphismUnitQuotient K A
      ((σ : inertiaGroup K A) : decompositionGroup K A) x,
    (valueDisplacementClass_eq_one_iff (K := K) A
      ((σ : inertiaGroup K A) : decompositionGroup K A) x).mp
      (σ.property x)⟩

/-- States the theorem `valueTrivialAutomorphismUnit_coe`. -/
@[simp] theorem valueTrivialAutomorphismUnit_coe
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    (valueTrivialAutomorphismUnit K A σ x : Lˣ) =
      automorphismUnitQuotient K A
        ((σ : inertiaGroup K A) : decompositionGroup K A) x :=
  rfl

/-- States the theorem `valueTrivialAutomorphismUnit_one_arg`. -/
@[simp] theorem valueTrivialAutomorphismUnit_one_arg
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    valueTrivialAutomorphismUnit K A σ 1 = 1 := by
  ext
  simp [valueTrivialAutomorphismUnit, automorphismUnitQuotient_one_arg]

/-- States the theorem `valueTrivialAutomorphismUnit_mul_arg`. -/
theorem valueTrivialAutomorphismUnit_mul_arg
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x y : Lˣ) :
    valueTrivialAutomorphismUnit K A σ (x * y) =
      valueTrivialAutomorphismUnit K A σ x *
        valueTrivialAutomorphismUnit K A σ y := by
  ext
  simp [valueTrivialAutomorphismUnit, automorphismUnitQuotient_mul_arg]

/-- The character `χ_σ` is defined by:
for value-trivial inertia, `x ↦ σ x / x mod P` is a homomorphism
`Lˣ -> λˣ`. -/
def valueTrivialInertiaResidueUnitHom
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    Lˣ →* (IsLocalRing.ResidueField A)ˣ where
  toFun x :=
    A.unitGroupToResidueFieldUnits
      (valueTrivialAutomorphismUnit K A σ x)
  map_one' := by
    rw [valueTrivialAutomorphismUnit_one_arg]
    exact map_one A.unitGroupToResidueFieldUnits
  map_mul' x y := by
    rw [valueTrivialAutomorphismUnit_mul_arg]
    exact map_mul A.unitGroupToResidueFieldUnits
      (valueTrivialAutomorphismUnit K A σ x)
      (valueTrivialAutomorphismUnit K A σ y)

/-- States the theorem `valueTrivialInertiaResidueUnitHom_apply`. -/
@[simp] theorem valueTrivialInertiaResidueUnitHom_apply
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    valueTrivialInertiaResidueUnitHom K A σ x =
      A.unitGroupToResidueFieldUnits
        (valueTrivialAutomorphismUnit K A σ x) :=
  rfl

/-- Valuation-ring units are killed by the residue-unit character. -/
theorem unitGroup_le_valueTrivialInertiaResidueUnitHom_ker
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    A.unitGroup ≤ (valueTrivialInertiaResidueUnitHom K A σ).ker := by
  intro u hu
  rw [MonoidHom.mem_ker, valueTrivialInertiaResidueUnitHom_apply]
  let uA : A.unitGroup := valueTrivialAutomorphismUnit K A σ u
  have hprincipal :
      automorphismUnitQuotient K A
          ((σ : inertiaGroup K A) : decompositionGroup K A) u ∈
        A.principalUnitGroup :=
    inertia_automorphismUnitQuotient_mem_principalUnitGroup_of_mem_unitGroup
      (K := K) A (σ : inertiaGroup K A) hu
  have hker : uA ∈ A.unitGroupToResidueFieldUnits.ker := by
    rw [A.ker_unitGroupToResidueFieldUnits]
    change (uA : Lˣ) ∈ A.principalUnitGroup
    simpa [uA, valueTrivialAutomorphismUnit] using hprincipal
  change A.unitGroupToResidueFieldUnits uA = 1
  exact MonoidHom.mem_ker.mp hker

/-- Base-field units are killed by the residue-unit character. -/
theorem valueTrivialInertiaResidueUnitHom_baseUnit
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (a : Kˣ) :
    valueTrivialInertiaResidueUnitHom K A σ
        (Units.map (algebraMap K L).toMonoidHom a) = 1 := by
  rw [valueTrivialInertiaResidueUnitHom_apply]
  let uA : A.unitGroup :=
    valueTrivialAutomorphismUnit K A σ
      (Units.map (algebraMap K L).toMonoidHom a)
  have hprincipal :
      automorphismUnitQuotient K A
          ((σ : inertiaGroup K A) : decompositionGroup K A)
          (Units.map (algebraMap K L).toMonoidHom a) ∈
        A.principalUnitGroup := by
    rw [automorphismUnitQuotient_algebraMapUnit]
    exact A.principalUnitGroup.one_mem
  have hker : uA ∈ A.unitGroupToResidueFieldUnits.ker := by
    rw [A.ker_unitGroupToResidueFieldUnits]
    change (uA : Lˣ) ∈ A.principalUnitGroup
    simpa [uA, valueTrivialAutomorphismUnit] using hprincipal
  change A.unitGroupToResidueFieldUnits uA = 1
  exact MonoidHom.mem_ker.mp hker

/-- A value-trivial inertia element changes a unit representative only by a
valuation-ring unit, hence every residue-unit character is unchanged after
applying it to the representative. -/
theorem valueTrivialInertiaResidueUnitHom_mapEquiv_arg
    (A : _root_.ValuationSubring L)
    (σ τ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    valueTrivialInertiaResidueUnitHom K A σ
        (Units.mapEquiv
          ((((τ : inertiaGroup K A) : decompositionGroup K A) :
            L ≃ₐ[K] L).toMulEquiv) x) =
      valueTrivialInertiaResidueUnitHom K A σ x := by
  let q : Lˣ :=
    automorphismUnitQuotient K A
      ((τ : inertiaGroup K A) : decompositionGroup K A) x
  have hq_mem : q ∈ A.unitGroup :=
    (valueDisplacementClass_eq_one_iff (K := K) A
      ((τ : inertiaGroup K A) : decompositionGroup K A) x).mp
      (τ.property x)
  have harg :
      Units.mapEquiv
          ((((τ : inertiaGroup K A) : decompositionGroup K A) :
            L ≃ₐ[K] L).toMulEquiv) x =
        q * x := by
    ext
    simp [q, automorphismUnitQuotient, div_eq_mul_inv, mul_comm]
  rw [harg, map_mul]
  have hq :
      valueTrivialInertiaResidueUnitHom K A σ q = 1 :=
    MonoidHom.mem_ker.mp
      (unitGroup_le_valueTrivialInertiaResidueUnitHom_ker
        (K := K) A σ hq_mem)
  rw [hq, one_mul]

/-- The identity inertia element gives the trivial residue-unit character. -/
theorem valueTrivialInertiaResidueUnitHom_one
    (A : _root_.ValuationSubring L) (x : Lˣ) :
    valueTrivialInertiaResidueUnitHom K A
        (1 : valueTrivialInertiaGroup K A) x = 1 := by
  rw [valueTrivialInertiaResidueUnitHom_apply]
  have hunit :
      valueTrivialAutomorphismUnit K A
          (1 : valueTrivialInertiaGroup K A) x = 1 := by
    ext
    simp [valueTrivialAutomorphismUnit, automorphismUnitQuotient_one]
  rw [hunit]
  exact map_one A.unitGroupToResidueFieldUnits

/-- Prime-decomposition statement:
the residue-unit characters multiply with the inertia element. -/
theorem valueTrivialInertiaResidueUnitHom_mul
    (A : _root_.ValuationSubring L)
    (σ τ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    valueTrivialInertiaResidueUnitHom K A (σ * τ) x =
      valueTrivialInertiaResidueUnitHom K A σ x *
        valueTrivialInertiaResidueUnitHom K A τ x := by
  rw [valueTrivialInertiaResidueUnitHom_apply]
  have hunit :
      valueTrivialAutomorphismUnit K A (σ * τ) x =
        valueTrivialAutomorphismUnit K A σ
          (Units.mapEquiv
            ((((τ : inertiaGroup K A) : decompositionGroup K A) :
              L ≃ₐ[K] L).toMulEquiv) x) *
        valueTrivialAutomorphismUnit K A τ x := by
    ext
    simp [valueTrivialAutomorphismUnit, automorphismUnitQuotient_mul]
  rw [hunit, map_mul]
  change
    valueTrivialInertiaResidueUnitHom K A σ
        (Units.mapEquiv
          ((((τ : inertiaGroup K A) : decompositionGroup K A) :
            L ≃ₐ[K] L).toMulEquiv) x) *
      valueTrivialInertiaResidueUnitHom K A τ x =
    valueTrivialInertiaResidueUnitHom K A σ x *
      valueTrivialInertiaResidueUnitHom K A τ x
  rw [valueTrivialInertiaResidueUnitHom_mapEquiv_arg]

/-- Prime-decomposition statement:
the residue-unit character descends from representatives `x : Lˣ` to value
classes modulo valuation-ring units. -/
def valueClassToResidueUnits
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    Lˣ ⧸ A.unitGroup →* (IsLocalRing.ResidueField A)ˣ :=
  QuotientGroup.lift A.unitGroup
    (valueTrivialInertiaResidueUnitHom K A σ)
    (unitGroup_le_valueTrivialInertiaResidueUnitHom_ker (K := K) A σ)

/-- States the theorem `valueClassToResidueUnits_mk`. -/
@[simp] theorem valueClassToResidueUnits_mk
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    valueClassToResidueUnits K A σ
        (QuotientGroup.mk' A.unitGroup x) =
      valueTrivialInertiaResidueUnitHom K A σ x :=
  rfl

/-- States the theorem `valueTrivialInertiaResidueUnitHom_eq_one_of_mem_ramificationGroup`. -/
theorem valueTrivialInertiaResidueUnitHom_eq_one_of_mem_ramificationGroup
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A)
    (hσ : (σ : inertiaGroup K A) ∈ ramificationGroup K A)
    (x : Lˣ) :
    valueTrivialInertiaResidueUnitHom K A σ x = 1 := by
  rw [valueTrivialInertiaResidueUnitHom_apply]
  let uA : A.unitGroup := valueTrivialAutomorphismUnit K A σ x
  have hprincipal :
      automorphismUnitQuotient K A
          ((σ : inertiaGroup K A) : decompositionGroup K A) x ∈
        A.principalUnitGroup :=
    (mem_ramificationGroup_iff (K := K) A (σ : inertiaGroup K A)).mp hσ x
  have hker : uA ∈ A.unitGroupToResidueFieldUnits.ker := by
    rw [A.ker_unitGroupToResidueFieldUnits]
    change (uA : Lˣ) ∈ A.principalUnitGroup
    simpa [uA, valueTrivialAutomorphismUnit] using hprincipal
  change A.unitGroupToResidueFieldUnits uA = 1
  exact MonoidHom.mem_ker.mp hker

/-- Prime-decomposition statement:
for fixed `σ ∈ I_w`, the raw unit quotient is a group homomorphism
`Lˣ -> Lˣ / U^1`. -/
def inertiaUnitQuotientHom
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    Lˣ →* Lˣ ⧸ A.principalUnitGroup where
  toFun x := inertiaUnitQuotientClass K A σ x
  map_one' := by
    rw [inertiaUnitQuotientClass_eq_one_iff,
      automorphismUnitQuotient_one_arg]
    exact A.principalUnitGroup.one_mem
  map_mul' x y := by
    show
      QuotientGroup.mk' A.principalUnitGroup
          (automorphismUnitQuotient K A
            (σ : decompositionGroup K A) (x * y)) =
        QuotientGroup.mk' A.principalUnitGroup
            (automorphismUnitQuotient K A
              (σ : decompositionGroup K A) x) *
          QuotientGroup.mk' A.principalUnitGroup
            (automorphismUnitQuotient K A
              (σ : decompositionGroup K A) y)
    rw [automorphismUnitQuotient_mul_arg]
    exact map_mul (QuotientGroup.mk' A.principalUnitGroup)
      (automorphismUnitQuotient K A (σ : decompositionGroup K A) x)
      (automorphismUnitQuotient K A (σ : decompositionGroup K A) y)

/-- States the theorem `inertiaUnitQuotientHom_apply`. -/
@[simp] theorem inertiaUnitQuotientHom_apply
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (x : Lˣ) :
    inertiaUnitQuotientHom K A σ x =
      inertiaUnitQuotientClass K A σ x :=
  rfl

/-- The raw inertia quotient followed by `Lˣ/U^1 -> Lˣ/Aˣ` is exactly value
displacement. -/
theorem principalUnitQuotientToValueClass_comp_inertiaUnitQuotientHom
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    (principalUnitQuotientToValueClass A).comp
        (inertiaUnitQuotientHom K A σ) =
      valueDisplacementHom K A (σ : decompositionGroup K A) := by
  ext x
  rfl

/-- The raw quotient homomorphism kills the valuation-ring unit group. -/
theorem unitGroup_le_inertiaUnitQuotientHom_ker
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    A.unitGroup ≤ (inertiaUnitQuotientHom K A σ).ker := by
  intro u hu
  rw [MonoidHom.mem_ker, inertiaUnitQuotientHom_apply]
  exact inertiaUnitQuotientClass_eq_one_of_mem_unitGroup (K := K) A σ hu

/-- Prime-decomposition statement:
the raw character descends from representatives `x : Lˣ` to value classes
modulo valuation-ring units.  This is the quotient layer corresponding to
`Delta = w(L*)`. -/
def valueClassToPrincipalUnitQuotient
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    Lˣ ⧸ A.unitGroup →* Lˣ ⧸ A.principalUnitGroup :=
  QuotientGroup.lift A.unitGroup
    (inertiaUnitQuotientHom K A σ)
    (unitGroup_le_inertiaUnitQuotientHom_ker (K := K) A σ)

/-- States the theorem `valueClassToPrincipalUnitQuotient_mk`. -/
@[simp] theorem valueClassToPrincipalUnitQuotient_mk
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (x : Lˣ) :
    valueClassToPrincipalUnitQuotient K A σ
        (QuotientGroup.mk' A.unitGroup x) =
      inertiaUnitQuotientClass K A σ x :=
  rfl

/-- The image of base-field units in `Lˣ / A.unitGroup`.  This is the
subgroup that later realizes `Gamma` inside `Delta`. -/
def baseUnitToValueClass (A : _root_.ValuationSubring L) :
    Kˣ →* Lˣ ⧸ A.unitGroup :=
  (QuotientGroup.mk' A.unitGroup).comp
    (Units.map (algebraMap K L).toMonoidHom)

/-- States the theorem `baseUnitToValueClass_apply`. -/
@[simp] theorem baseUnitToValueClass_apply
    (A : _root_.ValuationSubring L) (a : Kˣ) :
    baseUnitToValueClass K A a =
      QuotientGroup.mk' A.unitGroup
        (Units.map (algebraMap K L).toMonoidHom a) :=
  rfl

/-- The subgroup of `Lˣ/A.unitGroup` generated by base-field value classes. -/
abbrev baseUnitValueClassSubgroup (A : _root_.ValuationSubring L) :
    Subgroup (Lˣ ⧸ A.unitGroup) :=
  (baseUnitToValueClass K A).range

/-- Provides the instance `baseUnitValueClassSubgroup_normal`. -/
instance baseUnitValueClassSubgroup_normal
    (A : _root_.ValuationSubring L) :
    (baseUnitValueClassSubgroup K A).Normal :=
  ⟨by
    intro n hn g
    have hconj : g * n * g⁻¹ = n := by
      rw [mul_comm g n, mul_assoc, mul_inv_cancel, mul_one]
    rw [hconj]
    exact hn⟩

/-- Base-field units map trivially under the descended raw character. -/
theorem valueClassToPrincipalUnitQuotient_baseUnit
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (a : Kˣ) :
    valueClassToPrincipalUnitQuotient K A σ
        (baseUnitToValueClass K A a) = 1 := by
  rw [baseUnitToValueClass_apply, valueClassToPrincipalUnitQuotient_mk]
  exact (inertiaUnitQuotientClass_eq_one_iff
    (K := K) A σ (Units.map (algebraMap K L).toMonoidHom a)).mpr (by
      rw [automorphismUnitQuotient_algebraMapUnit]
      exact A.principalUnitGroup.one_mem)

/-- The base-field value classes lie in the kernel of the descended raw
character. -/
theorem baseUnitValueClassSubgroup_le_valueClassToPrincipalUnitQuotient_ker
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    baseUnitValueClassSubgroup K A ≤
      (valueClassToPrincipalUnitQuotient K A σ).ker := by
  rintro _ ⟨a, rfl⟩
  rw [MonoidHom.mem_ker]
  exact valueClassToPrincipalUnitQuotient_baseUnit (K := K) A σ a

/-- Prime-decomposition statement:
the raw character descends further modulo the base value group.  This quotient
is the group-theoretic model of `Delta/Gamma` before identifying it with a
concrete value-group quotient. -/
def valueModuloBaseToPrincipalUnitQuotient
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) :
    (Lˣ ⧸ A.unitGroup) ⧸ baseUnitValueClassSubgroup K A →*
      Lˣ ⧸ A.principalUnitGroup :=
  QuotientGroup.lift (baseUnitValueClassSubgroup K A)
    (valueClassToPrincipalUnitQuotient K A σ)
    (baseUnitValueClassSubgroup_le_valueClassToPrincipalUnitQuotient_ker
      (K := K) A σ)

/-- States the theorem `valueModuloBaseToPrincipalUnitQuotient_mk`. -/
@[simp] theorem valueModuloBaseToPrincipalUnitQuotient_mk
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A)
    (x : Lˣ ⧸ A.unitGroup) :
    valueModuloBaseToPrincipalUnitQuotient K A σ
        (QuotientGroup.mk' (baseUnitValueClassSubgroup K A) x) =
      valueClassToPrincipalUnitQuotient K A σ x :=
  rfl

/-- States the theorem `valueModuloBaseToPrincipalUnitQuotient_mk_mk`. -/
@[simp] theorem valueModuloBaseToPrincipalUnitQuotient_mk_mk
    (A : _root_.ValuationSubring L) (σ : inertiaGroup K A) (x : Lˣ) :
    valueModuloBaseToPrincipalUnitQuotient K A σ
        (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
          (QuotientGroup.mk' A.unitGroup x)) =
      inertiaUnitQuotientClass K A σ x :=
  rfl

/-- The base value classes are killed by the residue-unit character. -/
theorem baseUnitValueClassSubgroup_le_valueClassToResidueUnits_ker
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    baseUnitValueClassSubgroup K A ≤
      (valueClassToResidueUnits K A σ).ker := by
  rintro _ ⟨a, rfl⟩
  rw [MonoidHom.mem_ker, baseUnitToValueClass_apply,
    valueClassToResidueUnits_mk]
  exact valueTrivialInertiaResidueUnitHom_baseUnit (K := K) A σ a

/-- Prime-decomposition statement:
the residue-unit character on `Delta/Gamma`, modeled as
`(Lˣ/Aˣ)/(Kˣ)`, for value-trivial inertia. -/
def valueModuloBaseToResidueUnits
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    (Lˣ ⧸ A.unitGroup) ⧸ baseUnitValueClassSubgroup K A →*
      (IsLocalRing.ResidueField A)ˣ :=
  QuotientGroup.lift (baseUnitValueClassSubgroup K A)
    (valueClassToResidueUnits K A σ)
    (baseUnitValueClassSubgroup_le_valueClassToResidueUnits_ker
      (K := K) A σ)

/-- States the theorem `valueModuloBaseToResidueUnits_mk`. -/
@[simp] theorem valueModuloBaseToResidueUnits_mk
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x : Lˣ ⧸ A.unitGroup) :
    valueModuloBaseToResidueUnits K A σ
        (QuotientGroup.mk' (baseUnitValueClassSubgroup K A) x) =
      valueClassToResidueUnits K A σ x :=
  rfl

/-- States the theorem `valueModuloBaseToResidueUnits_mk_mk`. -/
@[simp] theorem valueModuloBaseToResidueUnits_mk_mk
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) (x : Lˣ) :
    valueModuloBaseToResidueUnits K A σ
        (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
          (QuotientGroup.mk' A.unitGroup x)) =
      valueTrivialInertiaResidueUnitHom K A σ x :=
  rfl

/-- The inertia-character construction satisfies:
an element of `R_w` gives the trivial residue-unit character on
`Delta/Gamma`.  This is the kernel direction for the canonical map from
inertia to `Hom(Delta/Gamma, lambda*)`. -/
theorem valueModuloBaseToResidueUnits_eq_one_of_mem_ramificationGroup
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A)
    (hσ : (σ : inertiaGroup K A) ∈ ramificationGroup K A) :
    valueModuloBaseToResidueUnits K A σ = 1 := by
  apply QuotientGroup.monoidHom_ext
  apply QuotientGroup.monoidHom_ext
  apply MonoidHom.ext
  intro x
  simp only [MonoidHom.comp_apply,
    valueModuloBaseToResidueUnits_mk_mk,
    MonoidHom.one_apply]
  simpa using valueTrivialInertiaResidueUnitHom_eq_one_of_mem_ramificationGroup
    (K := K) A σ hσ x

/-- prime-decomposition theory:
`σ ↦ χ_σ`, realized on the group-theoretic model of `Delta/Gamma`.

For mathlib's valuation-subring stabilizer this is stated on the value-trivial
inertia subgroup; for a chosen valuation in the exact-extension sense this is the
ordinary inertia group. -/
def valueTrivialInertiaCharacterHom
    (A : _root_.ValuationSubring L) :
    valueTrivialInertiaGroup K A →*
      ((Lˣ ⧸ A.unitGroup) ⧸ baseUnitValueClassSubgroup K A →*
        (IsLocalRing.ResidueField A)ˣ) where
  toFun σ := valueModuloBaseToResidueUnits K A σ
  map_one' := by
    apply QuotientGroup.monoidHom_ext
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply,
      valueModuloBaseToResidueUnits_mk_mk,
      MonoidHom.one_apply]
    exact valueTrivialInertiaResidueUnitHom_one (K := K) A x
  map_mul' σ τ := by
    apply QuotientGroup.monoidHom_ext
    apply QuotientGroup.monoidHom_ext
    apply MonoidHom.ext
    intro x
    show
      valueModuloBaseToResidueUnits K A (σ * τ)
          (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
            (QuotientGroup.mk' A.unitGroup x)) =
        valueModuloBaseToResidueUnits K A σ
            (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
              (QuotientGroup.mk' A.unitGroup x)) *
          valueModuloBaseToResidueUnits K A τ
            (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
              (QuotientGroup.mk' A.unitGroup x))
    rw [valueModuloBaseToResidueUnits_mk_mk,
      valueModuloBaseToResidueUnits_mk_mk,
      valueModuloBaseToResidueUnits_mk_mk]
    exact valueTrivialInertiaResidueUnitHom_mul (K := K) A σ τ x

/-- States the theorem `valueTrivialInertiaCharacterHom_apply`. -/
@[simp] theorem valueTrivialInertiaCharacterHom_apply
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    valueTrivialInertiaCharacterHom K A σ =
      valueModuloBaseToResidueUnits K A σ :=
  rfl

/-- The ramification group is contained in the kernel of the character map. -/
theorem valueTrivialInertiaCharacterHom_mem_ker_of_mem_ramificationGroup
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A)
    (hσ : (σ : inertiaGroup K A) ∈ ramificationGroup K A) :
    σ ∈ (valueTrivialInertiaCharacterHom K A).ker := by
  rw [MonoidHom.mem_ker, valueTrivialInertiaCharacterHom_apply]
  exact valueModuloBaseToResidueUnits_eq_one_of_mem_ramificationGroup
    (K := K) A σ hσ

/-- Conversely, a value-trivial inertia element with trivial character lies in
the ramification group. -/
theorem mem_ramificationGroup_of_valueTrivialInertiaCharacterHom_mem_ker
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A)
    (hσ : σ ∈ (valueTrivialInertiaCharacterHom K A).ker) :
    (σ : inertiaGroup K A) ∈ ramificationGroup K A := by
  rw [mem_ramificationGroup_iff]
  intro x
  have hchar :
      valueModuloBaseToResidueUnits K A σ
          (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
            (QuotientGroup.mk' A.unitGroup x)) = 1 := by
    have hhom :
        valueTrivialInertiaCharacterHom K A σ = 1 :=
      MonoidHom.mem_ker.mp hσ
    have happ :=
      congrArg
        (fun f :
          (Lˣ ⧸ A.unitGroup) ⧸ baseUnitValueClassSubgroup K A →*
            (IsLocalRing.ResidueField A)ˣ =>
          f (QuotientGroup.mk' (baseUnitValueClassSubgroup K A)
            (QuotientGroup.mk' A.unitGroup x))) hhom
    simpa [valueTrivialInertiaCharacterHom_apply] using happ
  have hres :
      A.unitGroupToResidueFieldUnits
          (valueTrivialAutomorphismUnit K A σ x) = 1 := by
    rw [valueModuloBaseToResidueUnits_mk_mk] at hchar
    simpa only [valueTrivialInertiaResidueUnitHom_apply] using hchar
  have hker :
      valueTrivialAutomorphismUnit K A σ x ∈
        A.unitGroupToResidueFieldUnits.ker :=
    MonoidHom.mem_ker.mpr hres
  rw [A.ker_unitGroupToResidueFieldUnits] at hker
  have hker' :
      (valueTrivialAutomorphismUnit K A σ x : Lˣ) ∈
        A.principalUnitGroup := hker
  simpa [valueTrivialAutomorphismUnit] using hker'

/-- Prime-decomposition statement:
on value-trivial inertia, the kernel of `σ ↦ χ_σ` is exactly `R_w`. -/
theorem valueTrivialInertiaCharacterHom_mem_ker_iff
    (A : _root_.ValuationSubring L)
    (σ : valueTrivialInertiaGroup K A) :
    σ ∈ (valueTrivialInertiaCharacterHom K A).ker ↔
      (σ : inertiaGroup K A) ∈ ramificationGroup K A := by
  constructor
  · exact mem_ramificationGroup_of_valueTrivialInertiaCharacterHom_mem_ker
      (K := K) A σ
  · exact valueTrivialInertiaCharacterHom_mem_ker_of_mem_ramificationGroup
      (K := K) A σ

end ValuationSubring
end HilbertRamification

end
end RamificationTheory

end
