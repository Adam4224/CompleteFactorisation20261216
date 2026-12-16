-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0070
public import DZ436.P0074
public import DZ436.P0064
public import DZ436.P0072
public import DZ436.P0052
public import DZ436.P0068
public import DZ436.P0058
public import DZ436.P0065
public import DZ436.P0059
public import DZ436.P0032
public import DZ436.P0030
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConcreteReciprocityCanonical
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

namespace LocalClassFieldTheory
open RamificationTheory CyclicCohomology KummerTheory

open LocalFieldTheory

open ClassFormation

/-!
# Finite local reciprocity: canonicity of local reciprocity

The construction of local reciprocity realizes a finite Galois extension in
a fixed separable closure.  This file proves that the transported reciprocity
isomorphism is independent of that realization.  Two embeddings are extended
to an automorphism of the separable closure, and
the abstract reciprocity naturality theorem supplies the required naturality.
-/

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

 abbrev canonicalReciprocityAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

 abbrev AG (K : Type) [Field K] : Rep ℤ (canonicalReciprocityAbsoluteGalois K) :=
  intrinsicAbsoluteUnits K

 abbrev canonicalReciprocityAbstractBase (K : Type) [Field K] : ClosedSubgroup (canonicalReciprocityAbsoluteGalois K) :=
  intrinsicAbstractBase K

/-! ## Conjugating two realizations -/

/-- An automorphism of the separable closure carrying the image of `i` to
the image of `j`. -/
def finiteGaloisEmbeddingConjugator
    (i j : L →ₐ[K] SeparableClosure K) : canonicalReciprocityAbsoluteGalois K :=
  ((finiteGaloisFieldRangeEquivOfEmbedding K L i).symm.trans
    (finiteGaloisFieldRangeEquivOfEmbedding K L j)).liftNormal
      (SeparableClosure K)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The chosen absolute Galois conjugator carries one embedding to the other on every element. -/
@[simp]
theorem finiteGaloisEmbeddingConjugator_apply
    (i j : L →ₐ[K] SeparableClosure K) (x : L) :
    finiteGaloisEmbeddingConjugator K L i j (i x) = j x := by
  let ei := finiteGaloisFieldRangeEquivOfEmbedding K L i
  let ej := finiteGaloisFieldRangeEquivOfEmbedding K L j
  let e := ei.symm.trans ej
  have hi :
      algebraMap (finiteGaloisFieldRangeOfEmbedding K L i) (SeparableClosure K)
          (ei x) = i x := by
    rfl
  have hj :
      algebraMap (finiteGaloisFieldRangeOfEmbedding K L j) (SeparableClosure K)
          (e (ei x)) = j x := by
    dsimp only [e]
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  change e.liftNormal (SeparableClosure K) (i x) = j x
  rw [← hi, e.liftNormal_commutes, hj]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- Composing the first embedding with its conjugator gives the second embedding. -/
theorem finiteGaloisEmbeddingConjugator_comp
    (i j : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisEmbeddingConjugator K L i j).toAlgHom.comp i = j := by
  ext x
  exact congrArg Subtype.val
    (finiteGaloisEmbeddingConjugator_apply K L i j x)

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The two embedded field ranges are related by the chosen Galois conjugator. -/
theorem finiteGaloisFieldRange_conjugator
    (i j : L →ₐ[K] SeparableClosure K) :
    finiteGaloisFieldRangeOfEmbedding K L j =
      (finiteGaloisFieldRangeOfEmbedding K L i).map
        (finiteGaloisEmbeddingConjugator K L i j).toAlgHom := by
  let σ := finiteGaloisEmbeddingConjugator K L i j
  calc
    finiteGaloisFieldRangeOfEmbedding K L j =
        AlgHom.fieldRange (σ.toAlgHom.comp i) := by
      exact congrArg AlgHom.fieldRange
        (finiteGaloisEmbeddingConjugator_comp K L i j).symm
    _ = (finiteGaloisFieldRangeOfEmbedding K L i).map σ.toAlgHom :=
      (AlgHom.map_fieldRange i σ.toAlgHom).symm

omit [FiniteDimensional K L] [IsGalois K L] in
/-- With the right-exponent convention for abstract reciprocity, the conjugating
element is the inverse of the automorphism carrying `i` to `j`. -/
theorem finiteGaloisClosedFixingSubgroup_conjugator
    (i j : L →ₐ[K] SeparableClosure K) :
    conjugateClosedSubgroup
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (finiteGaloisEmbeddingConjugator K L i j)⁻¹ =
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j := by
  let σ := finiteGaloisEmbeddingConjugator K L i j
  apply ClosedSubgroup.ext
  have hs :
      (conjugateClosedSubgroup
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) σ⁻¹).toSubgroup =
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup := by
    ext τ
    have hc : τ ∈ (conjugateClosedSubgroup
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) σ⁻¹).toSubgroup ↔
        σ⁻¹ * τ * (σ⁻¹)⁻¹ ∈
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup :=
      conjugateClosedSubgroup_mem
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) σ⁻¹ τ
    rw [hc]
    change σ⁻¹ * τ * (σ⁻¹)⁻¹ ∈
        (finiteGaloisFieldRangeOfEmbedding K L i).fixingSubgroup ↔
      τ ∈ (finiteGaloisFieldRangeOfEmbedding K L j).fixingSubgroup
    rw [finiteGaloisFieldRange_conjugator K L i j]
    have hmap := IsGalois.map_fixingSubgroup
      (finiteGaloisFieldRangeOfEmbedding K L i)
      (finiteGaloisEmbeddingConjugator K L i j)
    have hmapmem := congrArg (fun H : Subgroup (canonicalReciprocityAbsoluteGalois K) => τ ∈ H) hmap
    have hmem := Subgroup.mem_pointwise_smul_iff_inv_smul_mem
      (a := MulAut.conj (finiteGaloisEmbeddingConjugator K L i j))
      (S := (finiteGaloisFieldRangeOfEmbedding K L i).fixingSubgroup)
      (x := τ)
    refine Iff.trans ?_ (Iff.of_eq hmapmem.symm)
    refine Iff.trans ?_ hmem.symm
    simp [σ, mul_assoc]
  exact congrArg (fun H : Subgroup (canonicalReciprocityAbsoluteGalois K) => H.carrier) hs

/-- The abstract base field is the top subgroup and hence is fixed by every
conjugation. -/
theorem finiteGaloisBase_conjugator
    (σ : canonicalReciprocityAbsoluteGalois K) : conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) σ = canonicalReciprocityAbstractBase K := by
  change conjugateClosedSubgroup
      (closedFixingSubgroup K (SeparableClosure K)
        (⊥ : IntermediateField K (SeparableClosure K))) σ =
    closedFixingSubgroup K (SeparableClosure K)
      (⊥ : IntermediateField K (SeparableClosure K))
  apply ClosedSubgroup.ext
  have hs :
      (conjugateClosedSubgroup
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))) σ).toSubgroup =
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup := by
    ext τ
    have hc : τ ∈ (conjugateClosedSubgroup
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K))) σ).toSubgroup ↔
        σ * τ * σ⁻¹ ∈
          (closedFixingSubgroup K (SeparableClosure K)
            (⊥ : IntermediateField K (SeparableClosure K))).toSubgroup :=
      conjugateClosedSubgroup_mem
        (closedFixingSubgroup K (SeparableClosure K)
          (⊥ : IntermediateField K (SeparableClosure K))) σ τ
    rw [hc]
    change σ * τ * σ⁻¹ ∈
        (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup ↔
      τ ∈ (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    simp
  exact congrArg (fun H : Subgroup (canonicalReciprocityAbsoluteGalois K) => H.carrier) hs

/-- The finite quotient attached to an explicit finite Galois realization. -/
 noncomputable instance
    finiteGaloisAbstractExtensionOfEmbedding_bundle_finite
    (i : L →ₐ[K] SeparableClosure K) :
    Finite ((canonicalReciprocityAbstractBase K).toSubgroup ⧸
      extensionSubgroup (canonicalReciprocityAbstractBase K)
        (finiteGaloisAbstractExtensionOfEmbedding K L i).field
        (finiteGaloisAbstractExtensionOfEmbedding K L i).below) :=
  (finiteGaloisAbstractExtensionOfEmbedding K L i).finite

/-- Raw quotient bridge for the explicit closed-fixing-subgroup presentation. -/
noncomputable instance finiteGaloisExtensionQuotientOfEmbedding_finite
    (i : L →ₐ[K] SeparableClosure K) :
    Finite ((canonicalReciprocityAbstractBase K).toSubgroup ⧸
      extensionSubgroup (canonicalReciprocityAbstractBase K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i))) :=
  baseFixingExtensionQuotient_finite K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)

/-- The representative in the base subgroup obtained by conjugating with
the automorphism carrying `i` to `j`. -/
def finiteGaloisConjugateBaseElement
    (i j : L →ₐ[K] SeparableClosure K) (τ : (canonicalReciprocityAbstractBase K).toSubgroup) :
    (canonicalReciprocityAbstractBase K).toSubgroup :=
  ⟨finiteGaloisEmbeddingConjugator K L i j * τ.1 *
      (finiteGaloisEmbeddingConjugator K L i j)⁻¹, by
    change _ ∈ (⊥ : IntermediateField K (SeparableClosure K)).fixingSubgroup
    rw [IntermediateField.fixingSubgroup_bot]
    exact Subgroup.mem_top _⟩

/-! ## The two vertical maps of the abstract reciprocity naturality theorem -/

 noncomputable def extensionQuotientCongr
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hN : (extensionSubgroup K L hLK).Normal]
    [hN' : (extensionSubgroup K' L' hL'K').Normal]
    (hK : K = K') (hL : L = L') :
    (K.toSubgroup ⧸ extensionSubgroup K L hLK) ≃*
      (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K') := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  exact MulEquiv.refl _

@[simp]
private theorem extensionQuotientCongr_mk
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hN : (extensionSubgroup K L hLK).Normal]
    [hN' : (extensionSubgroup K' L' hL'K').Normal]
    (hK : K = K') (hL : L = L') (x : K.toSubgroup) :
    extensionQuotientCongr hLK hL'K' hK hL (QuotientGroup.mk x) =
      QuotientGroup.mk
        (MulEquiv.subgroupCongr
          (congrArg (fun H : ClosedSubgroup Γ => H.toSubgroup) hK) x) := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  have hn : hN = hN' := Subsingleton.elim _ _
  subst hN'
  rfl

 noncomputable def finiteNormQuotientCongr
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (A : Rep ℤ Γ) {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hFinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hFinite' : Finite (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    (hK : K = K') (hL : L = L') :
    FiniteNormQuotient A K L hLK ≃+
      FiniteNormQuotient A K' L' hL'K' := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  exact AddEquiv.refl _

@[simp]
private theorem finiteNormQuotientCongr_finiteNormClass
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (A : Rep ℤ Γ) {K L K' L' : ClosedSubgroup Γ}
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hFinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hFinite' : Finite (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    (hK : K = K') (hL : L = L')
    (a : ambientFixedAddSubgroup A K) :
    finiteNormQuotientCongr A hLK hL'K' hK hL
        (finiteNormClass A K L hLK a) =
      finiteNormClass A K' L' hL'K'
        (AddEquiv.addSubgroupCongr
          (congrArg (ambientFixedAddSubgroup A) hK) a) := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  have hf : hFinite = hFinite' := Subsingleton.elim _ _
  subst hFinite'
  rfl

/-- Equality transport of both sides of the norm-residue symbol.  This is
the dependent-type form of replacing equal abstract fields in the abstract
reciprocity naturality theorem. -/
private theorem normResidueSymbol_congr
    {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    (D : DegreeData Γ) (A : Rep ℤ Γ) (v : ValuationData D A)
    (hcf : SatisfiesClassFieldAxiom A)
    [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [TotallyDisconnectedSpace Γ]
    (K L K' L' : ClosedSubgroup Γ)
    (hLK : L.toSubgroup ≤ K.toSubgroup)
    (hL'K' : L'.toSubgroup ≤ K'.toSubgroup)
    [hNormal : (extensionSubgroup K L hLK).Normal]
    [hNormal' : (extensionSubgroup K' L' hL'K').Normal]
    [hFinite : Finite (K.toSubgroup ⧸ extensionSubgroup K L hLK)]
    [hFinite' : Finite (K'.toSubgroup ⧸ extensionSubgroup K' L' hL'K')]
    [hAbsolute : Finite ((baseField Γ).toSubgroup ⧸
      extensionSubgroup (baseField Γ) K (le_baseField K))]
    [hAbsolute' : Finite ((baseField Γ).toSubgroup ⧸
      extensionSubgroup (baseField Γ) K' (le_baseField K'))]
    (hK : K = K') (hL : L = L') :
    let E : FiniteGaloisSubextension K :=
      ⟨L, hLK, hNormal, hFinite⟩
    let E' : FiniteGaloisSubextension K' :=
      ⟨L', hL'K', hNormal', hFinite'⟩
    let KF : FiniteAbstractField Γ := ⟨K, hAbsolute⟩
    let K'F : FiniteAbstractField Γ := ⟨K', hAbsolute'⟩
    let q := MulEquiv.toAdditive
      ((extensionQuotientCongr hLK hL'K' hK hL).abelianizationCongr)
    let b := finiteNormQuotientCongr A
      (hFinite := hFinite) (hFinite' := hFinite')
      hLK hL'K' hK hL
    q.toAddMonoidHom.comp
        (D.normResidueSymbol A v hcf KF E).toAddMonoidHom =
      (D.normResidueSymbol A v hcf K'F E').toAddMonoidHom.comp
        b.toAddMonoidHom := by
  subst K'
  subst L'
  have hp : hLK = hL'K' := Subsingleton.elim _ _
  subst hL'K'
  have hn : hNormal = hNormal' := Subsingleton.elim _ _
  subst hNormal'
  have hf : hFinite = hFinite' := Subsingleton.elim _ _
  subst hFinite'
  have ha : hAbsolute = hAbsolute' := Subsingleton.elim _ _
  subst hAbsolute'
  simp [extensionQuotientCongr, finiteNormQuotientCongr]
  apply AddMonoidHom.ext
  intro x
  rfl

section EmbeddingConjugation

theorem finiteGaloisEmbeddingConjugate_normal
    (i : L →ₐ[K] SeparableClosure K) (s : canonicalReciprocityAbsoluteGalois K) :
    (extensionSubgroup (conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
      (conjugateClosedSubgroup
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
      (conjugateClosedSubgroup_mono
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i)) s)).Normal :=
  conjugateExtension_normal (canonicalReciprocityAbstractBase K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)) s
    (hLnormal := (finiteGaloisAbstractExtensionOfEmbedding K L i).normal)

attribute [local instance] finiteGaloisEmbeddingConjugate_normal

/-- Conjugation between the two concrete presentations of the abstract extension quotient. -/
def finiteGaloisConjugationOfEmbeddings
    (i j : L →ₐ[K] SeparableClosure K) :
    (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient ≃*
      (finiteGaloisAbstractExtensionOfEmbedding K L j).extensionQuotient := by
  let hLK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K
    (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
  let e := finiteReciprocityNaturalityConjugation (canonicalReciprocityAbstractBase K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      hLK s
  let c := extensionQuotientCongr
    (conjugateClosedSubgroup_mono hLK s)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
  exact
    ((finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotientMulEquiv.trans
      (e.trans c)).trans
        (finiteGaloisAbstractExtensionOfEmbedding K L j).extensionQuotientMulEquiv.symm

/-- Conjugation between embedding models sends a quotient representative to its conjugate class. -/
@[simp]
theorem finiteGaloisConjugationOfEmbeddings_mk
    (i j : L →ₐ[K] SeparableClosure K) (τ : (canonicalReciprocityAbstractBase K).toSubgroup) :
    finiteGaloisConjugationOfEmbeddings K L i j (QuotientGroup.mk τ) =
      QuotientGroup.mk (finiteGaloisConjugateBaseElement K L i j τ) := by
  let hLK := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)
  change (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup at hLK
  let hLjK := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L j)
  change (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup at hLjK
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K s
  have hH : conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s =
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j :=
    finiteGaloisClosedFixingSubgroup_conjugator K L i j
  change extensionQuotientCongr
      (conjugateClosedSubgroup_mono hLK s)
      hLjK hB hH
      (finiteReciprocityNaturalityConjugation (canonicalReciprocityAbstractBase K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
        (QuotientGroup.mk τ)) = _
  rw [finiteReciprocityNaturalityConjugation_mk, extensionQuotientCongr_mk]
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  simp [finiteGaloisConjugateBaseElement,
    conjugateSubgroupEquiv_apply_coe, s, mul_assoc]

private theorem finiteGaloisConjugationOfEmbeddings_apply_factor
    (i j : L →ₐ[K] SeparableClosure K)
    (z : (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient) :
    let hLK := fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
    let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
    let hB := finiteGaloisBase_conjugator K s
    let hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    finiteGaloisConjugationOfEmbeddings K L i j z =
      extensionQuotientCongr
        (conjugateClosedSubgroup_mono hLK s)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
        (finiteReciprocityNaturalityConjugation (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s z) := by
  dsimp only
  unfold finiteGaloisConjugationOfEmbeddings
  rfl

private theorem finiteGaloisConjugationOfEmbeddings_abelianization_factor
    (i j : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient) :
    let hLK := fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
    let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
    let hB := finiteGaloisBase_conjugator K s
    let hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    (finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr z =
      (extensionQuotientCongr
        (conjugateClosedSubgroup_mono hLK s)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH).abelianizationCongr
        ((finiteReciprocityNaturalityConjugation (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          hLK s).abelianizationCongr z) := by
  dsimp only
  let hLK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
  let hLjK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  let e := finiteReciprocityNaturalityConjugation (canonicalReciprocityAbstractBase K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
  let c := extensionQuotientCongr
    (K := conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalReciprocityAbstractBase K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (conjugateClosedSubgroup_mono hLK s) hLjK
    (finiteGaloisBase_conjugator K s)
    (finiteGaloisClosedFixingSubgroup_conjugator K L i j)
  refine QuotientGroup.induction_on z ?_
  intro x
  change
    (finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
        (Group.Abelianization.of x) =
      c.abelianizationCongr (e.abelianizationCongr (Group.Abelianization.of x))
  exact (abelianizationCongr_of
      (finiteGaloisConjugationOfEmbeddings K L i j) x).trans
    ((congrArg Group.Abelianization.of
      (finiteGaloisConjugationOfEmbeddings_apply_factor K L i j x)).trans
      ((abelianizationCongr_of c (e x)).symm.trans
        (congrArg c.abelianizationCongr (abelianizationCongr_of e x).symm)))

section EmbeddingNormConjugation

@[instance_reducible]
 def finiteGaloisEmbeddingNormAddZeroClass
    (i : L →ₐ[K] SeparableClosure K) :=
  letI : Finite ((canonicalReciprocityAbstractBase K).toSubgroup ⧸
      extensionSubgroup (canonicalReciprocityAbstractBase K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L i))) :=
    finiteGaloisExtensionQuotientOfEmbedding_finite K L i
  show AddZeroClass (FiniteNormQuotient (AG K) (canonicalReciprocityAbstractBase K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i))) from
    (finiteNormQuotientAddCommGroup (AG K) (canonicalReciprocityAbstractBase K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      (fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i))).toAddZeroClass

attribute [local instance] finiteGaloisEmbeddingNormAddZeroClass

/-- Conjugation on the finite norm quotients, rewritten so that both its
source and target use the fixed concrete base subgroup. -/
def finiteGaloisNormConjugationOfEmbeddings
    (i j : L →ₐ[K] SeparableClosure K) :
    FiniteNormQuotient (AG K) (canonicalReciprocityAbstractBase K)
        (finiteGaloisAbstractExtensionOfEmbedding K L i).field
        (finiteGaloisAbstractExtensionOfEmbedding K L i).below →+
      FiniteNormQuotient (AG K) (canonicalReciprocityAbstractBase K)
        (finiteGaloisAbstractExtensionOfEmbedding K L j).field
        (finiteGaloisAbstractExtensionOfEmbedding K L j).below := by
  let hLK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L i).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K
    (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
  let e := finiteReciprocityNaturalityConjugationNormMap (AG K) (canonicalReciprocityAbstractBase K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
      hLK s
  letI := finite_conjugateExtension (canonicalReciprocityAbstractBase K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
  let c := finiteNormQuotientCongr (AG K)
    (K := conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalReciprocityAbstractBase K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (hFinite := finite_conjugateExtension (canonicalReciprocityAbstractBase K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (conjugateClosedSubgroup_mono hLK s)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
  have hi :
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field =
        finiteGaloisClosedFixingSubgroupOfEmbedding K L i := rfl
  have hj :
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j =
        (finiteGaloisAbstractExtensionOfEmbedding K L j).field := rfl
  let pre := finiteNormQuotientCongr (AG K)
    (hFinite :=
      finiteGaloisAbstractExtensionOfEmbedding_bundle_finite K L i)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L i)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below hLK rfl hi
  let post := finiteNormQuotientCongr (AG K)
    (hFinite := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (hFinite' :=
      finiteGaloisAbstractExtensionOfEmbedding_bundle_finite K L j)
    (fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j))
    (finiteGaloisAbstractExtensionOfEmbedding K L j).below rfl hj
  exact post.toAddMonoidHom.comp
    (c.toAddMonoidHom.comp (e.comp pre.toAddMonoidHom))

end EmbeddingNormConjugation

private theorem finiteGaloisNormConjugationOfEmbeddings_apply_factor
    (i j : L →ₐ[K] SeparableClosure K)
    (a : FiniteNormQuotient (AG K) (canonicalReciprocityAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below) :
    let hLK := fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L i)
    let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
    let hB := finiteGaloisBase_conjugator K s
    let hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    finiteGaloisNormConjugationOfEmbeddings K L i j a =
      finiteNormQuotientCongr (AG K)
        (hFinite := finite_conjugateExtension (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s)
        (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
        (conjugateClosedSubgroup_mono hLK s)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j)) hB hH
        (finiteReciprocityNaturalityConjugationNormMap (AG K) (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s a) := by
  dsimp only
  unfold finiteGaloisNormConjugationOfEmbeddings
  rfl

/-! ## Concrete comparison on representatives -/

private theorem baseFixingExtensionQuotientEquivGaloisGroup_mk_apply
    (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E] [IsGalois K E]
    (τ : (closedFixingSubgroup K Ω
      (⊥ : IntermediateField K Ω)).toSubgroup) (x : E) :
    E.val ((baseFixingExtensionQuotientEquivGaloisGroup K Ω E
      (QuotientGroup.mk τ)) x) = τ.1 (E.val x) := by
  have hq :
      baseFixingExtensionQuotientEquivAmbient K Ω E
          (QuotientGroup.mk τ) =
        QuotientGroup.mk' (closedFixingSubgroup K Ω E).toSubgroup τ.1 := by
    rfl
  have hn := InfiniteGalois.normalAutEquivQuotient_apply
    (closedFixingSubgroup K Ω E) τ.1
  change InfiniteGalois.normalAutEquivQuotient (closedFixingSubgroup K Ω E)
      (QuotientGroup.mk' _ τ.1) = _ at hn
  rw [baseFixingExtensionQuotientEquivGaloisGroup, MulEquiv.trans_apply, hq,
    MulEquiv.trans_apply, hn, AlgEquiv.autCongr_apply]
  simp only [AlgEquiv.trans_apply, IntermediateField.equivOfEq_symm,
    IntermediateField.equivOfEq_apply]
  change
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) τ.1)
      ⟨E.val x, _⟩ : IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) : Ω) =
      τ.1 (E.val x)
  calc
    (((AlgEquiv.restrictNormalHom
      (IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) τ.1)
      ⟨E.val x, _⟩ : IntermediateField.fixedField
        (closedFixingSubgroup K Ω E).toSubgroup) : Ω) =
        τ.1 (E.val x) := by
      rw [AlgEquiv.restrictNormalHom_apply]

/-- Formula for the quotient equivalence on a representative, expressed
without mentioning the auxiliary fixed-field equality used internally. -/
@[simp]
theorem finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
    (i : L →ₐ[K] SeparableClosure K) (τ : (canonicalReciprocityAbstractBase K).toSubgroup) (x : L) :
    i ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk τ)) x) = τ.1 (i x) := by
  let E := finiteGaloisFieldRangeOfEmbedding K L i
  let e := finiteGaloisFieldRangeEquivOfEmbedding K L i
  let g := baseFixingExtensionQuotientEquivGaloisGroup
    K (SeparableClosure K) E (QuotientGroup.mk τ)
  have hb := baseFixingExtensionQuotientEquivGaloisGroup_mk_apply
    K (SeparableClosure K) E τ (e x)
  have he (y : E) : i (e.symm y) = E.val y := by
    exact congrArg Subtype.val (e.apply_symm_apply y)
  change i (((e.autCongr).symm g) x) = τ.1 (i x)
  calc
    i (((e.autCongr).symm g) x) = E.val (g (e x)) := by
      simpa only [AlgEquiv.autCongr_symm, AlgEquiv.autCongr_apply,
        AlgEquiv.trans_apply, AlgEquiv.symm_symm] using he (g (e x))
    _ = τ.1 (E.val (e x)) := hb
    _ = τ.1 (i x) := rfl

/-- The explicit norm-quotient comparison sends a base-unit representative
to the same representative in the ordinary field norm quotient. -/
@[simp]
theorem finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit
    (i : L →ₐ[K] SeparableClosure K) (x : Kˣ) :
    finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
            (Additive.ofMul x))) =
      (MonoidHom.toAdditive (normClass K L))
        (Additive.ofMul x) := by
  calc
    finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i
        (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
            (Additive.ofMul x))) =
      (MulEquiv.toAdditive
        (normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
          (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i)))
        ((MonoidHom.toAdditive (normClass K (AlgHom.fieldRange i)))
          (Additive.ofMul x)) := by
      simp [AG, canonicalReciprocityAbstractBase, finiteGaloisClosedFixingSubgroupOfEmbedding,
        finiteGaloisFieldRangeOfEmbedding]
    _ = (MonoidHom.toAdditive (normClass K L)) (Additive.ofMul x) := by
      change Additive.ofMul
          ((normQuotientEquivOfNormSubgroupEq K (AlgHom.fieldRange i) L
            (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i))
              (normClass K (AlgHom.fieldRange i) x)) =
        Additive.ofMul (normClass K L x)
      exact congrArg Additive.ofMul
        (normQuotientEquivOfNormSubgroupEq_normClass K (AlgHom.fieldRange i) L
          (localNormSubgroup_fieldRange_eq K (SeparableClosure K) L i) x)

/-- On a base unit, conjugation of finite norm classes is the identity after
the target base subgroup is identified with the original base subgroup. -/
@[simp]
theorem finiteGaloisNormConjugationOfEmbeddings_finiteNormClass_baseUnit
    (i j : L →ₐ[K] SeparableClosure K) (x : Kˣ) :
    finiteGaloisNormConjugationOfEmbeddings K L i j
        (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
          (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
          (fixingSubgroupLeBase K (SeparableClosure K)
            (finiteGaloisFieldRangeOfEmbedding K L i))
          (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
            (Additive.ofMul x))) =
      finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
        (finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
        (fixingSubgroupLeBase K (SeparableClosure K)
          (finiteGaloisFieldRangeOfEmbedding K L j))
        (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x)) := by
  let hLK := fixingSubgroupLeBase K (SeparableClosure K)
    (finiteGaloisFieldRangeOfEmbedding K L i)
  let s := (finiteGaloisEmbeddingConjugator K L i j)⁻¹
  have hB := finiteGaloisBase_conjugator K s
  have hH : conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s =
      finiteGaloisClosedFixingSubgroupOfEmbedding K L j :=
    finiteGaloisClosedFixingSubgroup_conjugator K L i j
  let hConjFinite := finite_conjugateExtension (canonicalReciprocityAbstractBase K)
    (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s
  let a := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
    (Additive.ofMul x)
  have ha :
      AddEquiv.addSubgroupCongr
          (congrArg (ambientFixedAddSubgroup (AG K)) hB)
          (conjugateFixedElement (AG K) (canonicalReciprocityAbstractBase K) s a) =
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
        (Additive.ofMul x) := by
    apply Subtype.ext
    rw [AddEquiv.addSubgroupCongr_apply,
      conjugateFixedElement_coe]
    apply Additive.ext
    apply Units.ext
    change finiteGaloisEmbeddingConjugator K L i j
        (algebraMap K (SeparableClosure K) (x : K)) =
      algebraMap K (SeparableClosure K) (x : K)
    exact (finiteGaloisEmbeddingConjugator K L i j).commutes (x : K)
  let hLjK : (finiteGaloisClosedFixingSubgroupOfEmbedding K L j).toSubgroup ≤
      (canonicalReciprocityAbstractBase K).toSubgroup :=
    fixingSubgroupLeBase K (SeparableClosure K)
      (finiteGaloisFieldRangeOfEmbedding K L j)
  let c := finiteNormQuotientCongr (AG K)
    (K := conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalReciprocityAbstractBase K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (hFinite := hConjFinite)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (conjugateClosedSubgroup_mono hLK s) hLjK hB hH
  have hfactor := finiteGaloisNormConjugationOfEmbeddings_apply_factor K L i j
    (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK a)
  have hnorm := finiteReciprocityNaturalityConjugationNormMap_finiteNormClass
    (AG K) (canonicalReciprocityAbstractBase K) (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) hLK s a
  have hclass := finiteNormQuotientCongr_finiteNormClass (AG K)
    (K := conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
    (L := conjugateClosedSubgroup
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L i) s)
    (K' := canonicalReciprocityAbstractBase K) (L' := finiteGaloisClosedFixingSubgroupOfEmbedding K L j)
    (hFinite := hConjFinite)
    (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
    (conjugateClosedSubgroup_mono hLK s) hLjK hB hH
    (conjugateFixedElement (AG K) (canonicalReciprocityAbstractBase K) s a)
  exact hfactor.trans ((congrArg c hnorm).trans
    (hclass.trans (congrArg (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
      (finiteGaloisClosedFixingSubgroupOfEmbedding K L j) hLjK) ha)))

/-! ## The two outer comparison squares -/

/-- The concrete quotient identification is unchanged by conjugating the
chosen realization. -/
theorem finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation
    (i j : L →ₐ[K] SeparableClosure K)
    (z : Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient) :
    (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr z) =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr z := by
  refine QuotientGroup.induction_on z ?_
  intro q
  have hraw :
      finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j
          (finiteGaloisConjugationOfEmbeddings K L i j q) =
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q := by
    refine QuotientGroup.induction_on q ?_
    intro τ
    rw [finiteGaloisConjugationOfEmbeddings_mk]
    apply AlgEquiv.ext
    intro x
    apply j.injective
    let σ := finiteGaloisEmbeddingConjugator K L i j
    calc
      j ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j
          (QuotientGroup.mk
            (finiteGaloisConjugateBaseElement K L i j τ))) x) =
          (finiteGaloisConjugateBaseElement K L i j τ).1 (j x) :=
        finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
          K L j (finiteGaloisConjugateBaseElement K L i j τ) x
      _ = σ (τ.1 (i x)) := by
        have hinv : σ⁻¹ (j x) = i x := by
          apply σ.injective
          simp [σ]
        simp [finiteGaloisConjugateBaseElement, σ, hinv]
      _ = σ (i ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
          (QuotientGroup.mk τ)) x)) := by
        exact congrArg σ
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
            K L i τ x).symm
      _ = j ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
          (QuotientGroup.mk τ)) x) :=
        finiteGaloisEmbeddingConjugator_apply K L i j _
  calc
    (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
          (Group.Abelianization.of q)) =
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        (Group.Abelianization.of
          (finiteGaloisConjugationOfEmbeddings K L i j q)) :=
      congrArg
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr
        (abelianizationCongr_of
          (finiteGaloisConjugationOfEmbeddings K L i j) q)
    _ = Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j
          (finiteGaloisConjugationOfEmbeddings K L i j q)) :=
      abelianizationCongr_of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j) _
    _ = Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q) :=
      congrArg Group.Abelianization.of hraw
    _ = (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr
        (Group.Abelianization.of q) :=
      (abelianizationCongr_of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i) q).symm

/-- Additive form of the preceding source comparison. -/
theorem finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation_additive
    (i j : L →ₐ[K] SeparableClosure K)
    (z : Additive (Group.Abelianization
      (finiteGaloisAbstractExtensionOfEmbedding K L i).extensionQuotient)) :
    MulEquiv.toAdditive
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr)
        (MulEquiv.toAdditive
          ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr) z) =
      MulEquiv.toAdditive
        ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr) z := by
  apply Additive.toMul.injective
  exact finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation
    K L i j z.toMul

/-- The concrete norm-quotient identification is unchanged by conjugating
the chosen realization. -/
theorem finiteNormQuotientEquivEmbeddedNormQuotient_conjugation
    (i j : L →ₐ[K] SeparableClosure K)
    (a : FiniteNormQuotient (AG K) (canonicalReciprocityAbstractBase K)
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below) :
    finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L j
        (finiteGaloisNormConjugationOfEmbeddings K L i j a) =
      finiteNormQuotientEquivEmbeddedNormQuotient
        K (SeparableClosure K) L i a := by
  refine FiniteNormQuotient.induction_on (AG K) (canonicalReciprocityAbstractBase K)
    (finiteGaloisAbstractExtensionOfEmbedding K L i).field
    (finiteGaloisAbstractExtensionOfEmbedding K L i).below a ?_
  intro a₀
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let x : Additive Kˣ := e.symm a₀
  have hx : e x = a₀ := e.apply_symm_apply a₀
  rw [← hx]
  cases x with
  | ofMul x =>
      change finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L j
          (finiteGaloisNormConjugationOfEmbeddings K L i j
            (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
              (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
              (fixingSubgroupLeBase K (SeparableClosure K)
                (finiteGaloisFieldRangeOfEmbedding K L i))
              (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
                (Additive.ofMul x)))) =
        finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i
          (finiteNormClass (AG K) (canonicalReciprocityAbstractBase K)
            (finiteGaloisClosedFixingSubgroupOfEmbedding K L i)
            (fixingSubgroupLeBase K (SeparableClosure K)
              (finiteGaloisFieldRangeOfEmbedding K L i))
            (baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
              (Additive.ofMul x)))
      rw [finiteGaloisNormConjugationOfEmbeddings_finiteNormClass_baseUnit,
        finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit,
        finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit]

/-! ## The abstract reciprocity naturality theorem and embedding independence -/

/-- The final pointwise diagram chase: the source, middle, and target squares
determine the transported value without any further unfolding. -/
private theorem reciprocityTransport_pointwise
    {A B C D E F : Type}
    (q : A → B) (b : C → D)
    (ri : A ≃ C) (rj : B ≃ D)
    (ni : C → E) (nj : D → E)
    (si : A ≃ F) (sj : B ≃ F)
    (hsource : ∀ z, sj (q z) = si z)
    (hnorm : ∀ a, nj (b a) = ni a)
    (hforward : ∀ z, b (ri z) = rj (q z))
    (x : F) :
    ni (ri (si.symm x)) = nj (rj (sj.symm x)) := by
  have hq : q (si.symm x) = sj.symm x := by
    apply sj.injective
    calc
      sj (q (si.symm x)) = si (si.symm x) := hsource (si.symm x)
      _ = x := si.apply_symm_apply x
      _ = sj (sj.symm x) := (sj.apply_symm_apply x).symm
  calc
    ni (ri (si.symm x)) = nj (b (ri (si.symm x))) :=
      (hnorm (ri (si.symm x))).symm
    _ = nj (rj (q (si.symm x))) := congrArg nj (hforward (si.symm x))
    _ = nj (rj (sj.symm x)) := congrArg (fun z ↦ nj (rj z)) hq

/-- The additive transported reciprocity equivalence is independent of the
embedding into the fixed separable closure. -/
theorem concreteReciprocityAddEquivOfEmbedding_eq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (canonicalReciprocityAbsoluteGalois K)) (v : ValuationData D (AG K))
    (hcf : SatisfiesClassFieldAxiom (AG K)) :
    concreteReciprocityAddEquivOfEmbedding K L i D v hcf =
      concreteReciprocityAddEquivOfEmbedding K L j D v hcf := by
  let Ei := finiteGaloisAbstractExtensionOfEmbedding K L i
  let Ej := finiteGaloisAbstractExtensionOfEmbedding K L j
  let hBAbsolute : Finite ((baseField (canonicalReciprocityAbsoluteGalois K)).toSubgroup ⧸
      extensionSubgroup (baseField (canonicalReciprocityAbsoluteGalois K)) (canonicalReciprocityAbstractBase K) (le_baseField (canonicalReciprocityAbstractBase K))) := by
    exact (intrinsicFiniteAbstractBase K).finite
  let hEiNormal :
      (extensionSubgroup
        (intrinsicFiniteAbstractBase K).field Ei.field Ei.below).Normal :=
    Ei.normal
  let hEjNormal :
      (extensionSubgroup
        (intrinsicFiniteAbstractBase K).field Ej.field Ej.below).Normal :=
    Ej.normal
  let q := MulEquiv.toAdditive
    ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr)
  let b := finiteGaloisNormConjugationOfEmbeddings K L i j
  let ri := D.abstractReciprocityEquiv
    (AG K) v hcf (intrinsicFiniteAbstractBase K) Ei
  let rj := D.abstractReciprocityEquiv
    (AG K) v hcf (intrinsicFiniteAbstractBase K) Ej
  let ni := finiteNormQuotientEquivEmbeddedNormQuotient
    K (SeparableClosure K) L i
  let nj := finiteNormQuotientEquivEmbeddedNormQuotient
    K (SeparableClosure K) L j
  let si := MulEquiv.toAdditive
    ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i).abelianizationCongr)
  let sj := MulEquiv.toAdditive
    ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L j).abelianizationCongr)
  have hsource (z : Additive (Group.Abelianization Ei.extensionQuotient)) :
      sj (q z) = si z := by
    exact finiteGaloisAbstractQuotientEquivGaloisGroup_conjugation_additive
      K L i j z
  have hnorm (a : FiniteNormQuotient (AG K) (canonicalReciprocityAbstractBase K) Ei.field Ei.below) :
      nj (b a) = ni a := by
    exact finiteNormQuotientEquivEmbeddedNormQuotient_conjugation
      K L i j a
  have hinv :
      q.toAddMonoidHom.comp
          (D.normResidueSymbol (AG K) v hcf
            (intrinsicFiniteAbstractBase K) Ei).toAddMonoidHom =
        (D.normResidueSymbol (AG K) v hcf
          (intrinsicFiniteAbstractBase K) Ej).toAddMonoidHom.comp b := by
    let σ := finiteGaloisEmbeddingConjugator K L i j
    let Hi := finiteGaloisClosedFixingSubgroupOfEmbedding K L i
    let Hj := finiteGaloisClosedFixingSubgroupOfEmbedding K L j
    let hLK : Hi.toSubgroup ≤ (canonicalReciprocityAbstractBase K).toSubgroup :=
      fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L i)
    let hLjK : Hj.toSubgroup ≤ (canonicalReciprocityAbstractBase K).toSubgroup :=
      fixingSubgroupLeBase K (SeparableClosure K)
        (finiteGaloisFieldRangeOfEmbedding K L j)
    let s := σ⁻¹
    have hB := finiteGaloisBase_conjugator K σ⁻¹
    have hH := finiteGaloisClosedFixingSubgroup_conjugator K L i j
    let hConj := conjugateClosedSubgroup_mono hLK s
    let hHiNormal :
        (extensionSubgroup
          (intrinsicFiniteAbstractBase K).field Hi hLK).Normal := by
      exact (finiteGaloisAbstractExtensionOfEmbedding K L i).normal
    let hHiFinite : Finite
        ((intrinsicFiniteAbstractBase K).field.toSubgroup ⧸
          extensionSubgroup (intrinsicFiniteAbstractBase K).field Hi hLK) := by
      exact finiteGaloisExtensionQuotientOfEmbedding_finite K L i
    let hConjNormal :
        (extensionSubgroup ((intrinsicFiniteAbstractBase K).conjugate s).field
          (conjugateClosedSubgroup Hi s) hConj).Normal := by
      exact finiteGaloisEmbeddingConjugate_normal K L i s
    let hConjFinite := finite_conjugateExtension (canonicalReciprocityAbstractBase K) Hi hLK s
    let hConjAbsolute : Finite ((baseField (canonicalReciprocityAbsoluteGalois K)).toSubgroup ⧸
        extensionSubgroup (baseField (canonicalReciprocityAbsoluteGalois K))
          (conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
          (le_baseField (conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s))) :=
      Finite.of_equiv
        ((baseField (canonicalReciprocityAbsoluteGalois K)).toSubgroup ⧸
          extensionSubgroup (baseField (canonicalReciprocityAbsoluteGalois K)) (canonicalReciprocityAbstractBase K) (le_baseField (canonicalReciprocityAbstractBase K)))
        (by
          simpa [baseField] using
            (absoluteConjugateCosetEquiv (canonicalReciprocityAbstractBase K) s).symm)
    let q₀ := MonoidHom.toAdditive
      (normResidueNaturalityAbelianizedConjugation (canonicalReciprocityAbstractBase K) Hi hLK s).toMonoidHom
    let b₀ := finiteReciprocityNaturalityConjugationNormMap (AG K) (canonicalReciprocityAbstractBase K) Hi hLK s
    let qt := MulEquiv.toAdditive
      ((extensionQuotientCongr hConj hLjK hB hH).abelianizationCongr)
    let bt := finiteNormQuotientCongr (AG K)
      (hFinite := hConjFinite)
      (hFinite' := finiteGaloisExtensionQuotientOfEmbedding_finite K L j)
      hConj hLjK hB hH
    have hraw := D.normResidueNaturality_conjugation (AG K) v hcf
      (intrinsicFiniteAbstractBase K) Hi hLK s
    have htransport := normResidueSymbol_congr D (AG K) v hcf
      (conjugateClosedSubgroup (canonicalReciprocityAbstractBase K) s)
      (conjugateClosedSubgroup Hi s) (canonicalReciprocityAbstractBase K) Hj hConj hLjK hB hH
    apply AddMonoidHom.ext
    intro a
    have hrawa := DFunLike.congr_fun hraw a
    have htransporta := DFunLike.congr_fun htransport (b₀ a)
    have hcombined :
        qt (q₀ (D.normResidueSymbol (AG K) v hcf
          (intrinsicFiniteAbstractBase K) Ei a)) =
          D.normResidueSymbol (AG K) v hcf
            (intrinsicFiniteAbstractBase K) Ej (bt (b₀ a)) := by
      exact (congrArg qt hrawa).trans htransporta
    have hqfactor :
        q (D.normResidueSymbol (AG K) v hcf
          (intrinsicFiniteAbstractBase K) Ei a) =
          qt (q₀ (D.normResidueSymbol (AG K) v hcf
            (intrinsicFiniteAbstractBase K) Ei a)) := by
      change Additive.ofMul
          ((finiteGaloisConjugationOfEmbeddings K L i j).abelianizationCongr
            (D.normResidueSymbol (AG K) v hcf
              (intrinsicFiniteAbstractBase K) Ei a).toMul) =
        Additive.ofMul
          ((extensionQuotientCongr hConj hLjK hB hH).abelianizationCongr
            ((finiteReciprocityNaturalityConjugation (canonicalReciprocityAbstractBase K) Hi hLK s).abelianizationCongr
              (D.normResidueSymbol (AG K) v hcf
                (intrinsicFiniteAbstractBase K) Ei a).toMul))
      exact congrArg Additive.ofMul
        (finiteGaloisConjugationOfEmbeddings_abelianization_factor
          K L i j
          (D.normResidueSymbol (AG K) v hcf
            (intrinsicFiniteAbstractBase K) Ei a).toMul)
    have hbfactor : b a = bt (b₀ a) := by
      exact finiteGaloisNormConjugationOfEmbeddings_apply_factor K L i j a
    change q (D.normResidueSymbol (AG K) v hcf
      (intrinsicFiniteAbstractBase K) Ei a) =
      D.normResidueSymbol (AG K) v hcf
        (intrinsicFiniteAbstractBase K) Ej (b a)
    exact hqfactor.trans (hcombined.trans
      (congrArg (D.normResidueSymbol (AG K) v hcf
        (intrinsicFiniteAbstractBase K) Ej) hbfactor.symm))
  have hforward (z : Additive (Group.Abelianization Ei.extensionQuotient)) :
      b (ri z) = rj (q z) := by
    have hz := DFunLike.congr_fun hinv (ri z)
    change q (ri.symm (ri z)) = rj.symm (b (ri z)) at hz
    calc
      b (ri z) = rj (rj.symm (b (ri z))) :=
        (rj.apply_symm_apply (b (ri z))).symm
      _ = rj (q (ri.symm (ri z))) := congrArg rj hz.symm
      _ = rj (q z) := by rw [ri.symm_apply_apply]
  apply AddEquiv.ext
  intro x
  change ni (ri (si.symm x)) = nj (rj (sj.symm x))
  exact reciprocityTransport_pointwise q b ri.toEquiv rj.toEquiv ni nj
    si.toEquiv sj.toEquiv hsource hnorm hforward x

end EmbeddingConjugation

/-- Public multiplicative form of embedding independence. -/
theorem concreteReciprocityEquivOfEmbedding_eq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (canonicalReciprocityAbsoluteGalois K)) (v : ValuationData D (AG K))
    (hcf : SatisfiesClassFieldAxiom (AG K)) :
    concreteReciprocityEquivOfEmbedding K L i D v hcf =
      concreteReciprocityEquivOfEmbedding K L j D v hcf := by
  apply MulEquiv.ext
  intro x
  have h := DFunLike.congr_fun
    (concreteReciprocityAddEquivOfEmbedding_eq K L i j D v hcf)
    (Additive.ofMul x)
  exact congrArg Additive.toMul h

/-- Consequently the norm-residue symbol is also independent of the chosen
embedding. -/
theorem concreteNormResidueSymbolOfEmbedding_eq
    (i j : L →ₐ[K] SeparableClosure K)
    (D : DegreeData (canonicalReciprocityAbsoluteGalois K)) (v : ValuationData D (AG K))
    (hcf : SatisfiesClassFieldAxiom (AG K)) :
    concreteNormResidueSymbolOfEmbedding K L i D v hcf =
      concreteNormResidueSymbolOfEmbedding K L j D v hcf := by
  rw [concreteNormResidueSymbolOfEmbedding,
    concreteNormResidueSymbolOfEmbedding,
    concreteReciprocityEquivOfEmbedding_eq K L i j D v hcf]

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedComparison
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Abstract and concrete unramified Frobenius

This module compares the residue-degree construction on a fixed separable
closure with the ordinary unramified valuation extension and its arithmetic
Frobenius.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped ValuativeRel
open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation
open RamificationTheory.HilbertRamification.ValuationSubring

private theorem localSeparableResidueExtension_isAlgebraic
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    Algebra.IsAlgebraic
      (decompositionResidueField K (localSeparableValuationSubring K))
      (selectedResidueField (localSeparableValuationSubring K)) :=
  (decompositionResidueExtension_normal
    (K := K) (localSeparableValuationSubring K)).toIsAlgebraic

attribute [local instance] localSeparableResidueExtension_isAlgebraic


 abbrev unramifiedComparisonAbsoluteGalois (K : Type) [Field K] :=
  intrinsicAbsoluteGalois K

 abbrev unramifiedComparisonAbstractBase (K : Type) [Field K] :
    ClosedSubgroup (unramifiedComparisonAbsoluteGalois K) :=
  intrinsicAbstractBase K

 noncomputable def finiteResidueAbstractBase
    (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    DegreeData.FiniteResidueAbstractField (localResidueDatum K) :=
  (intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField (localResidueDatum K)

section BaseResidueDegree

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The intrinsic finite abstract base has residue degree one for the local
datum. -/
theorem intrinsicFiniteAbstractBase_residueDegree_eq_one :
    ((intrinsicFiniteAbstractBase K).residueDegree (localResidueDatum K) : ℕ) = 1 := by
  rw [intrinsicFiniteAbstractBase_eq_base,
    FiniteAbstractField.base_residueDegree]
  rfl

private theorem finiteResidueAbstractBase_residueDegree_eq_one :
    ((finiteResidueAbstractBase K).residueDegree : ℕ) = 1 := by
  change ((intrinsicFiniteAbstractBase K).residueDegree (localResidueDatum K) : ℕ) = 1
  exact intrinsicFiniteAbstractBase_residueDegree_eq_one K

end BaseResidueDegree

section BaseFrobeniusLift

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The chosen degree-one lift used in the abstract unramified Frobenius. -/
 noncomputable def abstractBaseFrobeniusLift :
    (unramifiedComparisonAbstractBase K).toSubgroup :=
  Classical.choose
    ((localResidueDatum K).normalizedDegree_surjective
      (finiteResidueAbstractBase K)
      (Multiplicative.ofAdd (1 : ZHat)))

private theorem abstractBaseFrobeniusLift_normalizedDegree :
    (localResidueDatum K).normalizedDegree
        (finiteResidueAbstractBase K)
        (abstractBaseFrobeniusLift K) =
      Multiplicative.ofAdd (1 : ZHat) :=
  Classical.choose_spec
    ((localResidueDatum K).normalizedDegree_surjective
      (finiteResidueAbstractBase K)
      (Multiplicative.ofAdd (1 : ZHat)))

private theorem abstractBaseFrobeniusLift_degree :
    localResidueDegree K (abstractBaseFrobeniusLift K).1 =
      Multiplicative.ofAdd (1 : ZHat) := by
  apply Multiplicative.ext
  have h :=
    (localResidueDatum K).residueDegree_nsmul_normalizedDegree
      (finiteResidueAbstractBase K)
      (abstractBaseFrobeniusLift K)
  rw [finiteResidueAbstractBase_residueDegree_eq_one K, one_nsmul,
    abstractBaseFrobeniusLift_normalizedDegree K] at h
  exact h.symm

/-- A degree-one element of the local absolute Galois group acts by the
arithmetic Frobenius on the selected residue algebraic closure. -/
private theorem localSeparableResidueAlgAction_eq_frobenius_of_degree_one
    (sigma : Gal((SeparableClosure K) / K))
    (hsigma : localResidueDegree K sigma =
      Multiplicative.ofAdd (1 : ZHat)) :
    localSeparableResidueAlgAction K sigma =
      FiniteField.frobeniusAlgEquivOfAlgebraic
        (decompositionResidueField K (localSeparableValuationSubring K))
        (selectedResidueField (localSeparableValuationSubring K)) := by
  let k := decompositionResidueField K (localSeparableValuationSubring K)
  let Omega := selectedResidueField (localSeparableValuationSubring K)
  let rho := localSeparableResidueAlgAction K sigma
  change residueAbsoluteDegreeIn k Omega rho =
      Multiplicative.ofAdd (1 : ZHat) at hsigma
  calc
    rho = residueAbsoluteFrobenius k Omega
        (residueAbsoluteDegreeIn k Omega rho) :=
      ((residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply rho).symm
    _ = residueAbsoluteFrobenius k Omega
        (Multiplicative.ofAdd (1 : ZHat)) := by rw [hsigma]
    _ = FiniteField.frobeniusAlgEquivOfAlgebraic k Omega :=
      residueAbsoluteFrobenius_one k Omega

end BaseFrobeniusLift

section

variable (K L : Type)
  [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K)
    (ValuativeRel.valuation L)]

 noncomputable instance comparisonIntegerRingIsIntegralClosure :
    IsIntegralClosure 𝒪[L] 𝒪[K] L :=
  localCompleteDVF_integerRing_isIntegralClosure K L

/-- A finite Galois extension of nonarchimedean local fields has a finite
extension of valuation integer rings.  The integral-closure proof is derived
from the chosen valuation extension, rather than exposed as an assumption. -/
noncomputable instance finiteGaloisLocalField_integerRing_moduleFinite :
    Module.Finite 𝒪[K] 𝒪[L] :=
  localCompleteDVF_integerRing_moduleFinite K L

variable
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L]

variable (i : L →ₐ[K] SeparableClosure K)

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] [IsGalois K L]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in
/-- Pulling the selected extension valuation on `Kˢᵉᵖ` back along a finite
separable embedding gives the given local valuation on the source field. -/
theorem localSeparableValuationSubring_comap_embedding
    [Algebra.IsSeparable K L] :
    (localSeparableValuationSubring K).comap i.toRingHom =
      (ValuativeRel.valuation L).valuationSubring := by
  let A := localSeparableValuationSubring K
  let B := A.comap i.toRingHom
  let C := (ValuativeRel.valuation L).valuationSubring
  have hBext : (localCompleteDVF K).valuation.HasExtension B.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change i (algebraMap K L x) ∈ A ↔
      x ∈ (localCompleteDVF K).valuation.valuationSubring
    rw [i.commutes]
    exact localSeparableValuationSubring_pullback K x
  have hCext : (localCompleteDVF K).valuation.HasExtension C.valuation := by
    apply
      ValuationTheory.DiscreteValuationField.Valuation.hasExtension_valuation_of_valuationSubring_pullback
    intro x
    change ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      (localCompleteDVF K).valuation x ≤ 1
    rw [_root_.Valuation.HasExtension.val_map_le_one_iff
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    rfl
  obtain ⟨target, htarget, _hintegral, _hFundamental⟩ :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.exists_integralClosure_standard_fundamental_identity
      (K := K) (L := L) (localCompleteDVF K)
  let : IsScalarTower (localCompleteDVF K).valuationSubring
      target.valuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isScalarTower_of_hasExtension
      (localCompleteDVF K).valuation target.valuation
  have hB : target.valuation.valuationSubring = B :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target B
  have hC : target.valuation.valuationSubring = C :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.target_valuationSubring_eq_of_finite_separable
      (localCompleteDVF K) target C
  exact hB.symm.trans hC

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in
/-- Reduction of an embedded finite extension into the selected residue
algebraic closure used by `localResidueDatum`. -/
noncomputable def finiteGaloisResidueEmbeddingOfEmbedding :
    𝓀[L] →+*
      selectedResidueField (localSeparableValuationSubring K) := by
  letI : Algebra L (SeparableClosure K) := i.toRingHom.toAlgebra
  have h := congrArg ValuationSubring.toSubring
    (localSeparableValuationSubring_comap_embedding K L i)
  change ((localSeparableValuationSubring K).comap i.toRingHom).toSubring =
    (ValuativeRel.valuation L).integer at h
  letI : IsLocalRing ((localSeparableValuationSubring K).comap i.toRingHom).toSubring := by
    change IsLocalRing ((localSeparableValuationSubring K).comap i.toRingHom)
    infer_instance
  let e : (ValuativeRel.valuation L).integer ≃+*
      ((localSeparableValuationSubring K).comap i.toRingHom).toSubring :=
    RingEquiv.subringCongr h.symm
  exact (valuationSubringComapResidueMap
      (F := L) (localSeparableValuationSubring K)).comp
    (IsLocalRing.ResidueField.mapEquiv e).toRingHom

omit [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in
/-- The residue embedding is reduction of the original field embedding. -/
@[simp] theorem finiteGaloisResidueEmbeddingOfEmbedding_residue
    (x : 𝒪[L]) :
    finiteGaloisResidueEmbeddingOfEmbedding K L i
        (IsLocalRing.residue 𝒪[L] x) =
      IsLocalRing.residue (localSeparableValuationSubring K)
        (⟨i (x : L), by
          have hx : (x : L) ∈
              (localSeparableValuationSubring K).comap i.toRingHom := by
            rw [localSeparableValuationSubring_comap_embedding K L i]
            exact x.property
          exact hx⟩ : localSeparableValuationSubring K) := by
  simp only [finiteGaloisResidueEmbeddingOfEmbedding]
  rfl

omit [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in
/-- The concrete residue action is the restriction of the selected absolute
residue action along the chosen finite Galois embedding. -/
theorem finiteGaloisResidueEmbeddingOfEmbedding_equivariant
    (τ : (unramifiedComparisonAbstractBase K).toSubgroup) (x : 𝓀[L]) :
    finiteGaloisResidueEmbeddingOfEmbedding K L i
        (galoisGroupResidueAlgEquivOfIsIntegralClosure K L
          (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
            (QuotientGroup.mk τ)) x) =
      localSeparableResidueAlgAction K τ.1
        (finiteGaloisResidueEmbeddingOfEmbedding K L i x) := by
  let A := localSeparableValuationSubring K
  let σ : Gal(L / K) :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk τ)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  let jO : 𝒪[L] → A := fun y =>
    ⟨i (y : L), by
      have hy : (y : L) ∈ A.comap i.toRingHom := by
        rw [localSeparableValuationSubring_comap_embedding K L i]
        exact y.property
      exact hy⟩
  let σa : 𝒪[L] :=
    galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ a
  let aA : A := jO a
  let σaA : A := jO σa
  let τD : decompositionGroup K A :=
    toDecompositionGroupOfEqTop K A
      (localSeparableDecompositionGroup_eq_top K) τ.1
  have hσaA : σaA = τD • aA := by
    apply Subtype.ext
    exact finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
      K L i τ (a : L)
  calc
    finiteGaloisResidueEmbeddingOfEmbedding K L i
        (galoisGroupResidueAlgEquivOfIsIntegralClosure K L σ
          (IsLocalRing.residue 𝒪[L] a)) =
      finiteGaloisResidueEmbeddingOfEmbedding K L i
        (IsLocalRing.residue 𝒪[L] σa) := by
          congr 1
    _ = IsLocalRing.residue A σaA := by
      simpa only [jO, σaA] using
        finiteGaloisResidueEmbeddingOfEmbedding_residue K L i σa
    _ = IsLocalRing.residue A (τD • aA) := by rw [hσaA]
    _ = localSeparableResidueAlgAction K τ.1
        (IsLocalRing.residue A aA) := by
      change IsLocalRing.residue A (τD • aA) =
        residueAlgActionOfEqTop K A
          (localSeparableDecompositionGroup_eq_top K) τ.1
            (IsLocalRing.residue A aA)
      exact (decompositionGroupResidueAction_residue
        (K := K) A τD aA).symm
    _ = localSeparableResidueAlgAction K τ.1
        (finiteGaloisResidueEmbeddingOfEmbedding K L i
          (IsLocalRing.residue 𝒪[L] a)) := by
      rw [finiteGaloisResidueEmbeddingOfEmbedding_residue]

/-! ## Comparison of unramifiedness -/

/-- An actually unramified finite Galois extension gives an unramified
extension for the abstract local residue datum. -/
theorem finiteGaloisAbstractExtensionOfEmbedding_isUnramified :
    (finiteGaloisAbstractExtensionOfEmbedding K L i).IsUnramified
      (localResidueDatum K) := by
  apply ((finiteGaloisAbstractExtensionOfEmbedding K L i).isUnramified_iff_inertia_le
    (localResidueDatum K)).2
  intro g hg
  let A := localSeparableValuationSubring K
  let k := decompositionResidueField K A
  let Omega := selectedResidueField A
  let τ : (unramifiedComparisonAbstractBase K).toSubgroup := ⟨g, hg.1⟩
  let q : Gal(L / K) :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk τ)
  have hdegree : localResidueDegree K g = 1 := hg.2
  have hdegree' :
      residueAbsoluteDegreeIn k Omega
        (localSeparableResidueAlgAction K g) = 1 := hdegree
  have hlocal :
      localSeparableResidueAlgAction K g = 1 := by
    calc
      localSeparableResidueAlgAction K g =
          residueAbsoluteFrobenius k Omega
            (residueAbsoluteDegreeIn k Omega
              (localSeparableResidueAlgAction K g)) :=
        ((residueAbsoluteFrobeniusEquivIn k Omega).apply_symm_apply
          (localSeparableResidueAlgAction K g)).symm
      _ = residueAbsoluteFrobenius k Omega 1 := by rw [hdegree']
      _ = 1 := map_one _
  have hresidue :
      galoisGroupResidueAlgEquivOfIsIntegralClosure K L q = 1 := by
    apply AlgEquiv.ext
    intro x
    apply (finiteGaloisResidueEmbeddingOfEmbedding K L i).injective
    rw [finiteGaloisResidueEmbeddingOfEmbedding_equivariant K L i τ x]
    change localSeparableResidueAlgAction K g
        (finiteGaloisResidueEmbeddingOfEmbedding K L i x) =
      finiteGaloisResidueEmbeddingOfEmbedding K L i x
    rw [hlocal]
    rfl
  have hq : q = 1 := by
    apply
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
        K L
    rw [map_one]
    exact hresidue
  change g ∈
    (finiteGaloisFieldRangeOfEmbedding K L i).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  rcases hz with ⟨x, rfl⟩
  have hrestrict :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding_mk_apply
      K L i τ x
  change i (q x) = g (i x) at hrestrict
  rw [hq] at hrestrict
  exact hrestrict.symm

/-! ## Frobenius normalization -/

section AbstractUnramifiedFrobenius

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [LocalFieldTheory.IsNonarchimedeanLocalField.IsUnramifiedValuedExtension K L] in
theorem finiteGaloisResidueBaseExtension_normal :
    (extensionSubgroup (finiteResidueAbstractBase K).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).field
      (finiteGaloisAbstractExtensionOfEmbedding K L i).below).Normal :=
  (finiteGaloisAbstractExtensionOfEmbedding K L i).normal

attribute [local instance] finiteGaloisResidueBaseExtension_normal

/-- Under the field-facing quotient equivalence, the abstract degree-one
unramified Frobenius is the actual arithmetic Frobenius of the unramified
valuation extension. -/
theorem finiteGaloisAbstractUnramifiedFrobenius_eq_arithmeticFrobenius :
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
        ((localResidueDatum K).unramifiedFrobenius
          (finiteResidueAbstractBase K)
          (finiteGaloisAbstractExtensionOfEmbedding K L i).field
          (finiteGaloisAbstractExtensionOfEmbedding K L i).below) =
      arithmeticFrobeniusOfUnramifiedValuation K L := by
  let phi := abstractBaseFrobeniusLift K
  let q : Gal(L / K) :=
    finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i
      (QuotientGroup.mk phi)
  have hselected :
      localSeparableResidueAlgAction K phi.1 =
        FiniteField.frobeniusAlgEquivOfAlgebraic
          (decompositionResidueField K
            (localSeparableValuationSubring K))
          (selectedResidueField
            (localSeparableValuationSubring K)) :=
    localSeparableResidueAlgAction_eq_frobenius_of_degree_one K phi.1
      (abstractBaseFrobeniusLift_degree K)
  have hcard :
      Nat.card
          (decompositionResidueField K
            (localSeparableValuationSubring K)) =
        Nat.card 𝓀[K] :=
    (Nat.card_congr
      (localBaseResidueEquivDecompositionResidue K).toEquiv).symm
  have hresidue :
      galoisGroupResidueAlgEquivOfIsIntegralClosure K L q =
        galoisGroupResidueAlgEquivOfIsIntegralClosure K L
          (arithmeticFrobeniusOfUnramifiedValuation K L) := by
    apply AlgEquiv.ext
    intro x
    apply (finiteGaloisResidueEmbeddingOfEmbedding K L i).injective
    rw [finiteGaloisResidueEmbeddingOfEmbedding_equivariant K L i phi x,
      hselected]
    simp only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
    rw [galoisGroupResidueAlgEquivOfIsIntegralClosure_arithmeticFrobenius_apply,
      map_pow, ← Nat.card_eq_fintype_card, hcard]
  have hq : q = arithmeticFrobeniusOfUnramifiedValuation K L := by
    apply
      galoisGroupResidueAlgEquivHomOfIsIntegralClosure_injective_of_unramifiedValuation
        K L
    exact hresidue
  change q = arithmeticFrobeniusOfUnramifiedValuation K L
  exact hq

end AbstractUnramifiedFrobenius

end

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ConcreteReciprocityPrimeNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Concrete prime-norm evaluation

The abstract prime-norm formula is transported through an explicit
separable-closure realization. The resulting concrete norm-residue symbol
sends the transported base-field norm to the represented Galois automorphism.
-/

noncomputable section

namespace LocalClassFieldTheory

open LocalFieldTheory RamificationTheory CyclicCohomology KummerTheory
open ClassFormation

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

variable (i : L →ₐ[K] SeparableClosure K)

local notation "Eᵢ" => finiteGaloisAbstractExtensionOfEmbedding K L i

/-- The concrete local norm-residue symbol evaluated on the norm of a prime
element in the fixed field of a positive Frobenius lift.

The hypothesis on `x` identifies its image in the base fixed coefficient
group with the abstract relative norm, so the statement is independent of a
particular presentation of that norm. The right side is the abelianization
class of the actual `K`-automorphism of `L` represented by `q`. -/
theorem concreteNormResidueSymbolOfEmbedding_apply_primeNorm
    (D : DegreeData (intrinsicAbsoluteGalois K)) (v : ValuationData D (intrinsicAbsoluteUnits K))
    (hcf : SatisfiesClassFieldAxiom (intrinsicAbsoluteUnits K))
    (q : (Eᵢ).extensionQuotient)
    (sigma : D.FrobeniusElements
      ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D) (Eᵢ).field (Eᵢ).below)
    (hsigma : D.frobeniusRestriction
      ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D) (Eᵢ).field (Eᵢ).below sigma = q)
    (pi : ambientFixedAddSubgroup (intrinsicAbsoluteUnits K)
      (D.frobeniusFixedField ((intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D)
        (Eᵢ).field (Eᵢ).below sigma))
    (hpi :
      letI : Finite ((intrinsicFiniteAbstractBase K).field.toSubgroup ⧸
          extensionSubgroup (intrinsicFiniteAbstractBase K).field (Eᵢ).field (Eᵢ).below) := by
        change Finite ((intrinsicAbstractBase K).toSubgroup ⧸
          extensionSubgroup (intrinsicAbstractBase K) (Eᵢ).field (Eᵢ).below)
        exact (Eᵢ).finite
      let KR := (intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D
      let S := D.frobeniusFixedField KR (Eᵢ).field (Eᵢ).below sigma
      letI : Finite ((baseField (intrinsicAbsoluteGalois K)).toSubgroup ⧸
          extensionSubgroup (baseField (intrinsicAbsoluteGalois K)) S (le_baseField S)) :=
        D.frobeniusFixedField_absoluteFinite
          (intrinsicFiniteAbstractBase K) (Eᵢ).field (Eᵢ).below sigma
      let Sigma : FiniteAbstractField (intrinsicAbsoluteGalois K) := ⟨S, inferInstance⟩
      v.IsPrimeElement Sigma pi)
    (x : Kˣ)
    (hx :
      let KR := (intrinsicFiniteAbstractBase K).toFiniteResidueAbstractField D
      let S := D.frobeniusFixedField KR (Eᵢ).field (Eᵢ).below sigma
      let hSB := D.frobeniusFixedField_le KR (Eᵢ).field (Eᵢ).below sigma
      letI : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
          extensionSubgroup (intrinsicAbstractBase K) S hSB) :=
        D.frobeniusFixedField_finite
          KR (Eᵢ).field (Eᵢ).below sigma
      baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
          (Additive.ofMul x) =
        relativeNorm
          (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) S hSB pi) :
    concreteNormResidueSymbolOfEmbedding K L i D v hcf x =
      Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q) := by
  dsimp only at hx
  let BK := intrinsicFiniteAbstractBase K
  let hEfinite : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) (Eᵢ).field (Eᵢ).below) :=
    (Eᵢ).finite
  let hBKEfinite : Finite (BK.field.toSubgroup ⧸
      extensionSubgroup BK.field (Eᵢ).field (Eᵢ).below) := by
    change Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) (Eᵢ).field (Eᵢ).below)
    exact hEfinite
  let KR := BK.toFiniteResidueAbstractField D
  let S := D.frobeniusFixedField KR (Eᵢ).field (Eᵢ).below sigma
  let hSB := D.frobeniusFixedField_le
    KR (Eᵢ).field (Eᵢ).below sigma
  let hSBfinite : Finite ((intrinsicAbstractBase K).toSubgroup ⧸
      extensionSubgroup (intrinsicAbstractBase K) S hSB) :=
    D.frobeniusFixedField_finite
      KR (Eᵢ).field (Eᵢ).below sigma
  let e := baseUnitsEquivGaloisAmbientFixed K (SeparableClosure K)
  let a := relativeNorm (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) S hSB pi
  have hbase : e (Additive.ofMul x) = a := by
    simpa only [BK, KR, S, hSB, e, a] using hx
  have hprimeNorm :
      D.finiteReciprocityHom (intrinsicAbsoluteUnits K) v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
          BK (Eᵢ).field (Eᵢ).below (Additive.ofMul q) =
        finiteNormClass (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) (Eᵢ).field (Eᵢ).below a := by
    simpa only [BK, KR, S, hSB, a] using
      D.finiteReciprocityHom_apply_eq_primeNormClass
        (intrinsicAbsoluteUnits K) v (v.classFieldAxiom_implies_unramifiedUnitCohomology hcf)
        BK (Eᵢ).field (Eᵢ).below
        (Additive.ofMul q) sigma hsigma pi hpi
  have hreciprocity :
      D.abstractReciprocityEquiv (intrinsicAbsoluteUnits K) v hcf BK Eᵢ
          (Additive.ofMul (Group.Abelianization.of q)) =
        finiteNormClass (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) (Eᵢ).field (Eᵢ).below a := by
    rw [D.abstractReciprocityEquiv_apply_of (intrinsicAbsoluteUnits K) v hcf BK Eᵢ q]
    exact hprimeNorm
  have hnormTransport :
      finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i
          (finiteNormClass (intrinsicAbsoluteUnits K) (intrinsicAbstractBase K) (Eᵢ).field (Eᵢ).below a) =
        Additive.ofMul (normClass K L x) := by
    rw [← hbase]
    convert
      finiteNormQuotientEquivEmbeddedNormQuotient_finiteNormClass_baseUnit
        K L i x using 1 <;>
      rfl
  have hsource :
      MulEquiv.toAdditive
          ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
            K L i).abelianizationCongr.symm)
          (Additive.ofMul (Group.Abelianization.of
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q))) =
        Additive.ofMul (Group.Abelianization.of q) := by
    change
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
          K L i).abelianizationCongr.symm
          (Group.Abelianization.of
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q)) =
        Group.Abelianization.of q
    rw [← abelianizationCongr_of
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i) q]
    exact
      (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
        K L i).abelianizationCongr.symm_apply_apply _
  have hforward :
      concreteReciprocityAddEquivOfEmbedding K L i D v hcf
          (Additive.ofMul (Group.Abelianization.of
            (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q))) =
        Additive.ofMul (normClass K L x) := by
    change
      finiteNormQuotientEquivEmbeddedNormQuotient
          K (SeparableClosure K) L i
          (D.abstractReciprocityEquiv (intrinsicAbsoluteUnits K) v hcf BK Eᵢ
            (MulEquiv.toAdditive
              ((finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                K L i).abelianizationCongr.symm)
              (Additive.ofMul (Group.Abelianization.of
                (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding
                  K L i q))))) =
        Additive.ofMul (normClass K L x)
    rw [hsource, hreciprocity, hnormTransport]
  change
    (concreteReciprocityEquivOfEmbedding K L i D v hcf).symm
        (normClass K L x) =
      Group.Abelianization.of
        (finiteGaloisAbstractQuotientEquivGaloisGroupOfEmbedding K L i q)
  apply (concreteReciprocityEquivOfEmbedding K L i D v hcf).injective
  rw [(concreteReciprocityEquivOfEmbedding K L i D v hcf).apply_symm_apply]
  exact (congrArg Additive.toMul hforward).symm

end LocalClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.Main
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
# Finite local reciprocity: the local reciprocity law

The residue Frobenius datum, the normalized henselian valuation, and the
class-field axiom constructed over the fixed separable closure are inserted
into the abstract reciprocity theorem.  The resulting isomorphism is independent of the
embedding used to realize the finite Galois extension in that closure.
-/

noncomputable section

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] [IsGalois K L]

/-- **Finite local reciprocity (Local Reciprocity Law).**  For every finite Galois
extension of nonarchimedean local fields, reciprocity gives the canonical
isomorphism
`G(L/K)ᵃᵇ ≃ Kˣ / N_{L/K}(Lˣ)`.

The coefficient module used in the construction is
`(SeparableClosure K)ˣ`, in the fixed-separable-closure model. -/
noncomputable def abelianizationEquivNormQuotient :
    Group.Abelianization (Gal(L / K)) ≃* NormQuotient K L :=
  concreteReciprocityEquiv K L
    (localResidueDatum K)
    (localHenselianValuation K)
    (separableClosureUnits_isClassFormation K)

/-- The isomorphism in the finite local reciprocity construction is independent of the embedding used to
realize `L/K` inside the fixed separable closure. -/
private theorem abelianizationEquivNormQuotient_eq_of_embedding
    (i : L →ₐ[K] SeparableClosure K) :
    abelianizationEquivNormQuotient K L =
      concreteReciprocityEquivOfEmbedding K L i
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) := by
  simpa [abelianizationEquivNormQuotient, concreteReciprocityEquiv] using
    (concreteReciprocityEquivOfEmbedding_eq K L
      (AlgebraicNumberTheory.separableEmbeddingIntoSeparableClosure K L) i
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K))

/-- The local norm-residue symbol is the inverse of reciprocity, preceded by
the quotient map from `Kˣ`. -/
noncomputable def localArtinMonoidHom :
    Kˣ →* Group.Abelianization (Gal(L / K)) :=
  (abelianizationEquivNormQuotient K L).symm.toMonoidHom.comp
    (normClass K L)

/-- The canonical local norm-residue symbol can be computed using any
explicit realization of the finite Galois extension in the fixed separable
closure.  This is the symbol-level form of the embedding independence in
the finite local reciprocity construction. -/
theorem localArtinMonoidHom_eq_of_embedding
    (i : L →ₐ[K] SeparableClosure K) :
    localArtinMonoidHom K L =
      concreteNormResidueSymbolOfEmbedding K L i
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) := by
  apply MonoidHom.ext
  intro x
  change (abelianizationEquivNormQuotient K L).symm
      (normClass K L x) =
    (concreteReciprocityEquivOfEmbedding K L i
      (localResidueDatum K)
      (localHenselianValuation K)
      (separableClosureUnits_isClassFormation K)).symm
        (normClass K L x)
  rw [abelianizationEquivNormQuotient_eq_of_embedding K L i]

/-- The local norm-residue symbol of the finite local reciprocity construction is surjective. -/
theorem localArtinMonoidHom_surjective :
    Function.Surjective (localArtinMonoidHom K L) :=
  (abelianizationEquivNormQuotient K L).symm.surjective.comp
    (QuotientGroup.mk'_surjective (localNormSubgroup K L))

/-- The kernel of the local norm-residue symbol is exactly the norm
subgroup `N_{L/K}(Lˣ)`. -/
theorem localArtinMonoidHom_ker :
    (localArtinMonoidHom K L).ker = localNormSubgroup K L := by
  ext x
  rw [MonoidHom.mem_ker]
  change
    (abelianizationEquivNormQuotient K L).symm
        (normClass K L x) = 1 ↔
      x ∈ localNormSubgroup K L
  constructor
  · intro hx
    have hx' := congrArg (abelianizationEquivNormQuotient K L) hx
    rw [(abelianizationEquivNormQuotient K L).apply_symm_apply, map_one] at hx'
    exact (normClass_eq_one_iff_mem K L x).mp hx'
  · intro hx
    have hq : normClass K L x = 1 :=
      (normClass_eq_one_iff_mem K L x).2 hx
    rw [hq, map_one]

end
end LocalClassFieldTheory

end

-- Begin source: ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.TopologicalReciprocity
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-!
# Topological finite local reciprocity

This module upgrades the algebraic finite local reciprocity isomorphism to a
homeomorphic group isomorphism.  The key input is that the norm subgroup of a
finite Galois extension is open.  Consequently its quotient is discrete, as
is the topological abelianization of the finite Krull Galois group.
-/

noncomputable section

namespace LocalClassFieldTheory

open scoped NNReal ValuativeRel
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

noncomputable local instance normQuotientTopologicalSpace
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [TopologicalSpace K] :
    TopologicalSpace (NormQuotient K L) := by
  change TopologicalSpace (Kˣ ⧸ localNormSubgroup K L)
  infer_instance

section NormSubgroupTopology

universe u

/-- The norm map restricted to valuation-ring units upstairs. -/
 def integerUnitNormMap
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : 𝒪[L]ˣ →* Kˣ :=
  (LocalFieldTheory.normUnits K L).comp (integerUnitsToFieldUnits L)

/-- The image of valuation-ring units under the field norm. -/
 def integerUnitNormSubgroup
    (K L : Type u) [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] : Subgroup Kˣ :=
  MonoidHom.range (integerUnitNormMap K L)

private theorem integerUnitNormSubgroup_isCompact
    (K L : Type u) [NontriviallyNormedField K] [NormedField L]
    [NormedAlgebra K L] [FiniteDimensional K L] [CompleteSpace K]
    [ValuativeRel L] [CompactSpace 𝒪[L]] :
    IsCompact (integerUnitNormSubgroup K L : Set Kˣ) := by
  have hcontinuous : Continuous (integerUnitNormMap K L) :=
    (normUnits_continuous_of_finiteDimensional K L).comp
      (integerUnitsToFieldUnits_continuous L)
  have hcompact : IsCompact (Set.univ : Set 𝒪[L]ˣ) := isCompact_univ
  have himage := hcompact.image hcontinuous
  change IsCompact (Set.range (integerUnitNormMap K L))
  simpa only [Set.image_univ] using himage

private theorem integerUnitNormSubgroup_eq_localNormSubgroup_inf_baseUnits
    (K L : Type u)
    [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    integerUnitNormSubgroup K L =
      localNormSubgroup K L ⊓ localBaseUnitSubgroup K := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨⟨integerUnitsToFieldUnits L a, rfl⟩, ?_⟩
    refine ⟨normIntegerUnits K L a, ?_⟩
    apply Units.ext
    rfl
  · rintro ⟨⟨y, hy⟩, ⟨a, ha⟩⟩
    have hxv : v K (Additive.ofMul x) = 0 := by
      rw [← ha]
      exact v_integerUnitsToFieldUnits K a
    have hnorm := v_normUnits_eq_residue_finrank_mul_of_isSeparable K L y
    change v K (Additive.ofMul (LocalFieldTheory.normUnits K L y)) =
      (@Module.finrank 𝓀[K] 𝓀[L] _ _
        (IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[L])) : Int) *
        v L (Additive.ofMul y) at hnorm
    have hproduct :
        (@Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[L])) : Int) *
          v L (Additive.ofMul y) = 0 := by
      rw [← hnorm, hy]
      exact hxv
    have hfinrank :
        (@Module.finrank 𝓀[K] 𝓀[L] _ _
          (IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[L])) : Int) ≠ 0 := by
      have hnat :
          @Module.finrank 𝓀[K] 𝓀[L] _ _
            (IsLocalRing.ResidueField.instModule (R := 𝒪[K]) (S := 𝒪[L])) ≠ 0 :=
        Nat.ne_of_gt Module.finrank_pos
      exact_mod_cast hnat
    have hyv : v L (Additive.ofMul y) = 0 :=
      (mul_eq_zero.mp hproduct).resolve_left hfinrank
    have hyvaluation : valuationMap L (Additive.ofMul y) = 0 := by
      rw [valuationMap_apply]
      exact hyv
    obtain ⟨b, hb⟩ :=
      (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero L y).2 hyvaluation
    refine ⟨b, ?_⟩
    change LocalFieldTheory.normUnits K L (integerUnitsToFieldUnits L b) = x
    rw [hb, hy]

private theorem localNormSubgroup_isOpen_of_compatibleLocalField
    (K L : Type)
    [NontriviallyNormedField K] [NormedField L] [NormedAlgebra K L]
    [CompleteSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional K L] [IsGalois K L]
    [Valuation.HasExtension (ValuativeRel.valuation K)
      (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] :
    IsOpen (localNormSubgroup K L : Set Kˣ) := by
  have hintersection :
      integerUnitNormSubgroup K L =
        localNormSubgroup K L ⊓ localBaseUnitSubgroup K :=
    integerUnitNormSubgroup_eq_localNormSubgroup_inf_baseUnits K L
  have hcompact : IsCompact (integerUnitNormSubgroup K L : Set Kˣ) :=
    integerUnitNormSubgroup_isCompact K L
  have hclosed : IsClosed (integerUnitNormSubgroup K L : Set Kˣ) :=
    hcompact.isClosed

  let : Finite (Gal(L / K)) := by
    apply Nat.finite_of_card_ne_zero
    rw [IsGalois.card_aut_eq_finrank K L]
    exact Nat.ne_of_gt Module.finrank_pos
  let : Finite (Group.Abelianization (Gal(L / K))) :=
    Finite.of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  let : Finite (NormQuotient K L) :=
    Finite.of_equiv
      (Group.Abelianization (Gal(L / K)))
      (abelianizationEquivNormQuotient K L).toEquiv
  let : Finite (Kˣ ⧸ localNormSubgroup K L) := by
    change Finite (NormQuotient K L)
    infer_instance
  let : (localNormSubgroup K L).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  let : ((localNormSubgroup K L).subgroupOf
      (localBaseUnitSubgroup K)).FiniteIndex := inferInstance

  have hrelativeClosed :
      IsClosed
        ((localNormSubgroup K L).subgroupOf (localBaseUnitSubgroup K) :
          Set (localBaseUnitSubgroup K)) := by
    have hpreimage :
        IsClosed ((fun z : localBaseUnitSubgroup K => (z : Kˣ)) ⁻¹'
          (integerUnitNormSubgroup K L : Set Kˣ)) :=
      hclosed.preimage continuous_subtype_val
    rw [show
        ((localNormSubgroup K L).subgroupOf (localBaseUnitSubgroup K) :
            Set (localBaseUnitSubgroup K)) =
          (fun z : localBaseUnitSubgroup K => (z : Kˣ)) ⁻¹'
            (integerUnitNormSubgroup K L : Set Kˣ) by
      ext z
      change (z : Kˣ) ∈ localNormSubgroup K L ↔
        (z : Kˣ) ∈ integerUnitNormSubgroup K L
      rw [hintersection]
      constructor
      · intro hz
        exact ⟨hz, z.property⟩
      · exact fun hz => hz.1]
    exact hpreimage

  have hrelativeOpen :
      IsOpen
        ((localNormSubgroup K L).subgroupOf (localBaseUnitSubgroup K) :
          Set (localBaseUnitSubgroup K)) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ hrelativeClosed
  have himageOpen :
      IsOpen (Subtype.val ''
        ((localNormSubgroup K L).subgroupOf (localBaseUnitSubgroup K) :
          Set (localBaseUnitSubgroup K))) :=
    (localBaseUnitSubgroup_isOpen K).isOpenMap_subtype_val _ hrelativeOpen
  have himage :
      Subtype.val ''
          ((localNormSubgroup K L).subgroupOf (localBaseUnitSubgroup K) :
            Set (localBaseUnitSubgroup K)) =
        (integerUnitNormSubgroup K L : Set Kˣ) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hintersection]
      exact ⟨hz, z.property⟩
    · intro hx
      have hx' := hx
      rw [hintersection] at hx'
      exact ⟨⟨x, hx'.2⟩, hx'.1, rfl⟩
  rw [himage] at himageOpen

  apply Subgroup.isOpen_mono
    (H₁ := integerUnitNormSubgroup K L)
    (H₂ := localNormSubgroup K L) ?_ himageOpen
  intro x hx
  rw [hintersection] at hx
  exact hx.1

/-- The norm subgroup of a finite Galois extension of a nonarchimedean local
field is open in the native topology of the base-field unit group. -/
theorem localNormSubgroup_isOpen
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    IsOpen (localNormSubgroup K L : Set Kˣ) := by
  let : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  let : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  let : (Valued.v : Valuation K
      (ValuativeRel.ValueGroupWithZero K)).RankOne :=
    { hom' := ValuativeRel.IsRankLeOne.nonempty.some.emb (R := K) |>.comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := ValuativeRel.IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : NontriviallyNormedField K :=
    Valued.toNontriviallyNormedField
      (L := K) (Γ₀ := ValuativeRel.ValueGroupWithZero K)

  let : NontriviallyNormedField L :=
    spectralNorm.nontriviallyNormedField K L
  let : NormedAlgebra K L := spectralNorm.normedAlgebra K L
  let : CompleteSpace L := spectralNorm.completeSpace K L
  let : LocallyCompactSpace L :=
    LocallyCompactSpace.of_finiteDimensional_of_complete K L
  let : IsUltrametricDist L :=
    ⟨fun x y z => by
      change ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖
      rw [← sub_add_sub_cancel x y z]
      exact isNonarchimedean_spectralNorm
        (K := K) (L := L) (x - y) (y - z)⟩
  let : Valued L ℝ≥0 := NormedField.toValued
  let vL : Valuation L ℝ≥0 := Valued.v
  let : vL.IsNontrivial :=
    (inferInstance : (NormedField.valuation (K := L)).IsNontrivial)
  let : ValuativeRel L := ValuativeRel.ofValuation vL
  let : vL.Compatible := Valuation.Compatible.ofValuation vL
  let : ValuativeRel.IsNontrivial L :=
    (ValuativeRel.isNontrivial_iff_isNontrivial vL).2 inferInstance
  let : IsValuativeTopology L :=
    isValuativeTopology_of_valued_ofValuation L ℝ≥0
  let : IsNonarchimedeanLocalField L :=
    { toIsValuativeTopology := inferInstance
      toLocallyCompactSpace := inferInstance
      toIsNontrivial := inferInstance }

  let : (ValuativeRel.valuation K).HasExtension
      (ValuativeRel.valuation L) := by
    apply Valuation.HasExtension.ofComapInteger
    ext x
    change ValuativeRel.valuation L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
    rw [← (ValuativeRel.valuation L).vle_one_iff, vL.vle_one_iff]
    change spectralNorm K L (algebraMap K L x) ≤ 1 ↔
      ValuativeRel.valuation K x ≤ 1
    rw [spectralNorm_extends]
    exact Valued.toNormedField.norm_le_one_iff

  let : Algebra.IsIntegral 𝒪[K] 𝒪[L] := ⟨by
    intro y
    apply IsIntegral.tower_bot
      (R := 𝒪[K]) (A := 𝒪[L]) (B := L)
      (Subring.subtype_injective (ValuativeRel.valuation L).integer)
    have hyv : vL (y : L) ≤ 1 := by
      apply (vL.vle_one_iff).1
      apply ((ValuativeRel.valuation L).vle_one_iff).2
      exact y.property
    have hynorm : ‖(y : L)‖ ≤ 1 := by
      have hynormNN : ‖(y : L)‖₊ ≤ 1 := by
        simpa [vL, NormedField.valuation_apply] using hyv
      exact_mod_cast hynormNN
    change spectralNorm K L (y : L) ≤ 1 at hynorm
    have hcoeffNorm :
        ∀ n : ℕ, ‖(minpoly K (y : L)).coeff n‖ ≤ 1 :=
      (spectralValue_le_one_iff
        (minpoly.monic (Algebra.IsIntegral.isIntegral (y : L)))).1
        (by simpa [spectralNorm] using hynorm)
    have hcoeff :
        (↑(minpoly K (y : L)).coeffs : Set K) ⊆
          (ValuativeRel.valuation K).integer := by
      intro c hc
      obtain ⟨n, _hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
      exact ((ValuativeRel.valuation K).mem_integer_iff _).2
        (Valued.toNormedField.norm_le_one_iff.mp (hcoeffNorm n))
    let p : Polynomial 𝒪[K] :=
      (minpoly K (y : L)).toSubring
        (ValuativeRel.valuation K).integer hcoeff
    refine ⟨p, ?_, ?_⟩
    · exact (Polynomial.monic_toSubring
        (minpoly K (y : L)) (ValuativeRel.valuation K).integer hcoeff).2
          (minpoly.monic (Algebra.IsIntegral.isIntegral (y : L)))
    · have hmaproot :
          Polynomial.aeval (y : L)
            (p.map (algebraMap 𝒪[K] K)) = 0 := by
        dsimp only [p]
        rw [show algebraMap 𝒪[K] K =
          (ValuativeRel.valuation K).integer.subtype from rfl,
          Polynomial.map_toSubring]
        exact minpoly.aeval K (y : L)
      rwa [Polynomial.aeval_map_algebraMap K (y : L) p] at hmaproot⟩

  let : Algebra.IsIntegral
      (ValuativeRel.valuation K).valuationSubring
      (ValuativeRel.valuation L).valuationSubring := by
    change Algebra.IsIntegral 𝒪[K] 𝒪[L]
    infer_instance
  let hIntegralClosure : IsIntegralClosure
      (ValuativeRel.valuation L).valuationSubring
      (ValuativeRel.valuation K).valuationSubring L :=
    ValuationTheory.DiscreteValuationField.Valuation.valuationSubring_isIntegralClosure_of_isIntegral
      (ValuativeRel.valuation K) (ValuativeRel.valuation L)
  let : IsIntegralClosure 𝒪[L] 𝒪[K] L := by
    change IsIntegralClosure
      (ValuativeRel.valuation L).valuationSubring
      (ValuativeRel.valuation K).valuationSubring L
    exact hIntegralClosure

  exact localNormSubgroup_isOpen_of_compatibleLocalField K L

/-- The native quotient topology on the finite norm quotient is discrete. -/
theorem normQuotient_discrete
    (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :
    DiscreteTopology (NormQuotient K L) := by
  let N := localNormSubgroup K L
  change DiscreteTopology (Kˣ ⧸ N)
  apply QuotientGroup.discreteTopology
  simpa only [N] using localNormSubgroup_isOpen K L

end NormSubgroupTopology

section TopologicalReciprocity

variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] [IsGalois K L]

 theorem commutator_topologicalClosure_eq
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] :
    Subgroup.topologicalClosure (commutator G) = commutator G := by
  apply le_antisymm
  · exact Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_discrete _)
  · exact Subgroup.le_topologicalClosure _

/-- For a finite-dimensional Galois extension, algebraic and topological
abelianization agree as multiplicative groups. -/
noncomputable def topologicalAbelianization_finite_equiv :
    Group.Abelianization (Gal(L / K)) ≃* TopologicalAbelianization (Gal(L / K)) := by
  let h : Subgroup.topologicalClosure (commutator (Gal(L / K))) =
      commutator (Gal(L / K)) :=
    commutator_topologicalClosure_eq (Gal(L / K))
  exact QuotientGroup.quotientMulEquivOfEq h.symm

/-- Finite local reciprocity as a homeomorphic group isomorphism from the
norm quotient to the topological abelianization of the Krull Galois group. -/
noncomputable def localReciprocityEquiv :
    NormQuotient K L ≃ₜ* TopologicalAbelianization (Gal(L / K)) := by
  letI : DiscreteTopology (NormQuotient K L) := normQuotient_discrete K L
  letI : DiscreteTopology (TopologicalAbelianization (Gal(L / K))) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  let e : NormQuotient K L ≃* TopologicalAbelianization (Gal(L / K)) :=
    (abelianizationEquivNormQuotient K L).symm.trans
      (topologicalAbelianization_finite_equiv K L)
  exact
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The underlying multiplicative equivalence is the algebraic reciprocity
isomorphism followed by the finite abelianization comparison. -/
theorem localReciprocityEquiv_toMulEquiv :
    (localReciprocityEquiv K L).toMulEquiv =
      (abelianizationEquivNormQuotient K L).symm.trans
        (topologicalAbelianization_finite_equiv K L) := by
  rfl

/-- The quotient map to the norm quotient, bundled as a continuous
homomorphism for the native quotient topology. -/
noncomputable def normClassContinuous :
    Kˣ →ₜ* NormQuotient K L :=
  { normClass K L with
    continuous_toFun := QuotientGroup.continuous_mk }

/-- The continuous finite local Artin map. -/
noncomputable def localArtinMap :
    Kˣ →ₜ* TopologicalAbelianization (Gal(L / K)) :=
  (ContinuousMonoidHom.toContinuousMonoidHom (localReciprocityEquiv K L)).comp
    (normClassContinuous K L)

/-- Forgetting the topology and comparing finite abelianizations recovers the
algebraic local Artin homomorphism. -/
theorem localArtinMap_toMonoidHom :
    (topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
        (localArtinMap K L).toMonoidHom =
      localArtinMonoidHom K L := by
  ext x
  change
    (topologicalAbelianization_finite_equiv K L).symm
        (localReciprocityEquiv K L (normClass K L x)) =
      (abelianizationEquivNormQuotient K L).symm
        (normClass K L x)
  rw [show localReciprocityEquiv K L (normClass K L x) =
      topologicalAbelianization_finite_equiv K L
        ((abelianizationEquivNormQuotient K L).symm
          (normClass K L x)) by
    change (localReciprocityEquiv K L).toMulEquiv
        (normClass K L x) = _
    rw [localReciprocityEquiv_toMulEquiv]
    rfl]
  exact (topologicalAbelianization_finite_equiv K L).symm_apply_apply _

/-- The continuous local Artin map is canonical: after forgetting topology,
it agrees with the reciprocity symbol computed from any realization of the
extension in the fixed separable closure. -/
theorem localArtinMap_embedding_independent
    (i : L →ₐ[K] SeparableClosure K) :
    (topologicalAbelianization_finite_equiv K L).symm.toMonoidHom.comp
        (localArtinMap K L).toMonoidHom =
      concreteNormResidueSymbolOfEmbedding K L i
        (localResidueDatum K)
        (localHenselianValuation K)
        (separableClosureUnits_isClassFormation K) := by
  rw [localArtinMap_toMonoidHom,
    localArtinMonoidHom_eq_of_embedding K L i]

/-- The continuous finite local Artin map is surjective. -/
theorem localArtinMap_surjective :
    Function.Surjective (localArtinMap K L) :=
  (localReciprocityEquiv K L).surjective.comp
    (QuotientGroup.mk'_surjective (localNormSubgroup K L))

/-- The kernel of the continuous finite local Artin map is the norm
subgroup. -/
theorem localArtinMap_ker :
    (localArtinMap K L).toMonoidHom.ker = localNormSubgroup K L := by
  ext x
  rw [MonoidHom.mem_ker]
  change
    localReciprocityEquiv K L (normClass K L x) = 1 ↔
      x ∈ localNormSubgroup K L
  rw [← map_one (localReciprocityEquiv K L)]
  rw [(localReciprocityEquiv K L).apply_eq_iff_eq]
  exact normClass_eq_one_iff_mem K L x

/-- The canonical first-isomorphism equivalence induced by the continuous
local Artin map. -/
noncomputable def localArtinMap_quotientKerEquiv :
    Kˣ ⧸ (localArtinMap K L).toMonoidHom.ker ≃*
      TopologicalAbelianization (Gal(L / K)) :=
  QuotientGroup.quotientKerEquivOfSurjective
    (localArtinMap K L).toMonoidHom (localArtinMap_surjective K L)

/-- The first-isomorphism equivalence sends the class of a field unit to its
image under the local Artin map. -/
@[simp]
theorem localArtinMap_quotientKerEquiv_mk (x : Kˣ) :
    localArtinMap_quotientKerEquiv K L (QuotientGroup.mk x) =
      localArtinMap K L x := by
  rfl

end TopologicalReciprocity

end LocalClassFieldTheory

end

end
