-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0028
public import DZ436.P0002
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Archimedean
public import Mathlib.GroupTheory.FiniteIndexNormalSubgroup
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

@[expose] public section

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainFiniteReciprocity
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

universe u

namespace ClassFormation

open KummerTheory

open CyclicCohomology

open CategoryTheory
open scoped BigOperators


/-!
# The abstract reciprocity construction, the finite reciprocity equivalence

This file carries out the descent preparation.  The reciprocity
value on the Frobenius semigroup is first mapped to the finite norm quotient.
We then compare two lifts by their positive Frobenius exponents, construct
the degree-zero quotient between unequal lifts, and prove that this quotient
has zero finite reciprocity value.  Finally reciprocity multiplicativity supplies
additivity on the Frobenius semigroup, so the lift supplied by the finite degree-quotient decomposition descends to the additive reciprocity homomorphism of the finite reciprocity equivalence.
-/

noncomputable section

section finiteReciprocityValues

/-! Mathlib's `Rep ℤ G` forces its representation-bearing group `G` to `Type 0`. -/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The reciprocity value of a Frobenius element after passage from the
universal norm quotient to the finite quotient by `N_{L/K} A_L`. -/
def finiteReciprocityValue (D : DegreeData G) (A : Rep ℤ G)
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK) :
    FiniteNormQuotient A K.field L hLK :=
  D.maximalUnramifiedToFiniteNormQuotient A K.field L hLK
    (D.reciprocityMap A v K L hLK σ)

/-- reciprocity multiplicativity remains additive after passage from the universal norm
quotient to the finite quotient by `N_{L/K} A_L`. -/
theorem finiteReciprocityValue_mul
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (α β : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK) :
    D.finiteReciprocityValue A v K L hLK (α * β) =
      D.finiteReciprocityValue A v K L hLK α +
        D.finiteReciprocityValue A v K L hLK β := by
  unfold finiteReciprocityValue
  rw [D.reciprocityMap_mul A v hAxiom K L hLK α β]
  exact map_add
    (D.maximalUnramifiedToFiniteNormQuotient A K.field L hLK) _ _

/-- Formula for the finite Frobenius value using the chosen prime element
of its fixed field. -/
theorem finiteReciprocityValue_eq_primeNormClass
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK) :
    let KR := K.toFiniteResidueAbstractField D
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    letI : Finite ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) S (le_baseField S)) :=
      D.frobeniusFixedField_absoluteFinite K L hLK σ
    let Sigma : FiniteAbstractField G := ⟨S, inferInstance⟩
    D.finiteReciprocityValue A v K L hLK σ =
      finiteNormClass A K.field L hLK
        (relativeNorm A K.field S hSK (v.chosenPrimeElement Sigma)) := by
  dsimp only
  rw [finiteReciprocityValue,
    D.reciprocityMap_eq_chosenPrime A v K L hLK σ]
  exact D.maximalUnramifiedToFiniteNormQuotient_maximalUnramifiedNormClass
    A K.field L hLK _

/-- The same formula for any prime element of the fixed field.  Prime-choice
independence is exactly the reciprocity construction's consequence of the unit-cohomology axiom. -/
theorem finiteReciprocityValue_eq_primeNormClass_of_isPrime
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ))
    (hπ :
      let Sigma : FiniteAbstractField G :=
        { field := D.frobeniusFixedField
            (K.toFiniteResidueAbstractField D) L hLK σ
          finite := D.frobeniusFixedField_absoluteFinite K L hLK σ }
      v.IsPrimeElement Sigma π) :
    let KR := K.toFiniteResidueAbstractField D
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    D.finiteReciprocityValue A v K L hLK σ =
      finiteNormClass A K.field L hLK
        (relativeNorm A K.field S hSK π) := by
  dsimp only
  rw [finiteReciprocityValue,
    ← D.reciprocityValueOfPrime_eq_reciprocityMap
      A v hAxiom K L hLK σ π hπ]
  exact D.maximalUnramifiedToFiniteNormQuotient_maximalUnramifiedNormClass
    A K.field L hLK _

end DegreeData

end finiteReciprocityValues

section frobeniusLiftAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The quotient between two Frobenius lifts when the exponent of the first
is strictly smaller.  Its exponent is the positive difference. -/
def frobeniusLiftDifference (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ τ : D.FrobeniusElements K L hLK)
    (hdegree : D.frobeniusExponent K L hLK σ <
      D.frobeniusExponent K L hLK τ) :
    D.FrobeniusElements K L hLK := by
  let nσ := D.frobeniusExponent K L hLK σ
  let nτ := D.frobeniusExponent K L hLK τ
  let m := nτ - nσ
  have hm : 0 < m := Nat.sub_pos_of_lt hdegree
  refine ⟨σ.1⁻¹ * τ.1, m, hm, ?_⟩
  rw [map_mul, map_inv,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK τ]
  have hle : nσ ≤ nτ := Nat.le_of_lt hdegree
  change ((Multiplicative.ofAdd (1 : ZHat) : ZHatMul) ^ nσ)⁻¹ *
      (Multiplicative.ofAdd (1 : ZHat) : ZHatMul) ^ nτ =
    (Multiplicative.ofAdd (1 : ZHat) : ZHatMul) ^ m
  rw [← Nat.add_sub_of_le hle, pow_add]
  simp [m]

/-- The difference of two Frobenius lifts coerces to their ambient quotient difference. -/
@[simp]
theorem frobeniusLiftDifference_coe (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ τ : D.FrobeniusElements K L hLK)
    (hdegree : D.frobeniusExponent K L hLK σ <
      D.frobeniusExponent K L hLK τ) :
    (D.frobeniusLiftDifference K L hLK σ τ hdegree).1 =
      σ.1⁻¹ * τ.1 :=
  by simp [frobeniusLiftDifference]

/-- Multiplying the smaller lift by its quotient recovers the larger lift. -/
theorem mul_frobeniusLiftDifference (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ τ : D.FrobeniusElements K L hLK)
    (hdegree : D.frobeniusExponent K L hLK σ <
      D.frobeniusExponent K L hLK τ) :
    σ * D.frobeniusLiftDifference K L hLK σ τ hdegree = τ := by
  apply Subtype.ext
  rw [frobeniusMul_coe, frobeniusLiftDifference_coe]
  simp

/-- If the two lifts have the same restriction, their quotient restricts
trivially. -/
theorem frobeniusRestriction_frobeniusLiftDifference (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ τ : D.FrobeniusElements K L hLK)
    (hRestriction : D.frobeniusRestriction K L hLK σ =
      D.frobeniusRestriction K L hLK τ)
    (hdegree : D.frobeniusExponent K L hLK σ <
      D.frobeniusExponent K L hLK τ) :
    D.frobeniusRestriction K L hLK
      (D.frobeniusLiftDifference K L hLK σ τ hdegree) = 1 := by
  change D.extensionRestriction K.field L hLK
    (D.frobeniusLiftDifference K L hLK σ τ hdegree).1 = 1
  rw [D.frobeniusLiftDifference_coe K L hLK σ τ hdegree]
  rw [map_mul, map_inv]
  change (D.frobeniusRestriction K L hLK σ)⁻¹ *
      D.frobeniusRestriction K L hLK τ = 1
  rw [hRestriction, inv_mul_cancel]

end DegreeData

end frobeniusLiftAlgebra

section trivialRestrictionValues

/-! Mathlib's `Rep ℤ G` forces its representation-bearing group `G` to `Type 0`. -/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- A Frobenius lift restricting trivially to `L` has zero value in the
finite norm quotient. Its fixed field contains `L`, so its norm to `K` factors through
`N_{L/K}`. -/
theorem finiteReciprocityValue_eq_zero_of_restriction_eq_one
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hσ : D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK σ = 1) :
    D.finiteReciprocityValue A v K L hLK σ = 0 := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let S := D.frobeniusFixedField KR L hLK σ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le KR L hLK σ
  let hSL : S.toSubgroup ≤ L.toSubgroup :=
    D.frobeniusFixedField_le_of_restriction_eq_one
      KR L hLK σ hσ
  let hSfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let hSLfinite : Finite
      (L.toSubgroup ⧸ extensionSubgroup L S hSL) :=
    FiniteIntermediateField.finite_extension_of_le hSK hLK hSL
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let Sigma : FiniteAbstractField G := ⟨S, hSabsolute⟩
  rw [finiteReciprocityValue,
    D.reciprocityMap_eq_chosenPrime A v K L hLK σ]
  change D.maximalUnramifiedToFiniteNormQuotient A K.field L hLK
      (D.maximalUnramifiedNormClass A K.field L
        (relativeNorm A K.field S hSK (v.chosenPrimeElement Sigma))) = 0
  rw [D.maximalUnramifiedToFiniteNormQuotient_maximalUnramifiedNormClass]
  apply (finiteNormClass_eq_zero_iff A K.field L hLK _).2
  change relativeNorm A K.field S hSK (v.chosenPrimeElement Sigma) ∈
    (relativeNorm A K.field L hLK).range
  refine ⟨relativeNorm A L S hSL (v.chosenPrimeElement Sigma), ?_⟩
  let T : DegreeData.FiniteTower G :=
    { top := S
      middle := L
      base := K.field
      top_le_middle := hSL
      middle_le_base := hLK
      finiteTopQuotient := hSLfinite
      finiteBaseQuotient := hLfinite }
  exact T.norm_trans_apply A (v.chosenPrimeElement Sigma)

end DegreeData

end trivialRestrictionValues

section equalFrobeniusLifts

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- Equal restrictions and equal positive degrees give equal Frobenius
lifts.  This is the first case in the lift-independence proof. -/
theorem frobenius_eq_of_restriction_eq_of_exponent_eq (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    {σ τ : D.FrobeniusElements K L hLK}
    (hRestriction : D.frobeniusRestriction K L hLK σ =
      D.frobeniusRestriction K L hLK τ)
    (hExponent : D.frobeniusExponent K L hLK σ =
      D.frobeniusExponent K L hLK τ) :
    σ = τ := by
  apply D.frobenius_eq_of_restriction_eq_of_degree_eq
    K L hLK hRestriction
  rw [D.extensionNormalizedDegree_frobenius_eq_pow,
    D.extensionNormalizedDegree_frobenius_eq_pow, hExponent]

end DegreeData

end equalFrobeniusLifts

section liftComparison

/-! Mathlib's `Rep ℤ G` forces its representation-bearing group `G` to `Type 0`. -/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The complete degree comparison. Two lifts of the same
finite automorphism are either equal, or the larger-degree lift is the
smaller one times a positive Frobenius lift which restricts trivially and
therefore has zero value in the finite norm quotient. -/
theorem finiteReciprocityHom_lift_comparison
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ τ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hRestriction : D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK σ =
      D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK τ) :
    σ = τ ∨
      (∃ ι : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK,
        τ = σ * ι ∧
        D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK ι = 1 ∧
        D.finiteReciprocityValue A v K L hLK ι = 0) ∨
      (∃ ι : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK,
        σ = τ * ι ∧
        D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK ι = 1 ∧
        D.finiteReciprocityValue A v K L hLK ι = 0) := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  rcases lt_trichotomy
      (D.frobeniusExponent KR L hLK σ)
      (D.frobeniusExponent KR L hLK τ) with hlt | heq | hgt
  · right
    left
    let ι := D.frobeniusLiftDifference KR L hLK σ τ hlt
    refine ⟨ι, ?_, ?_, ?_⟩
    · exact (D.mul_frobeniusLiftDifference KR L hLK σ τ hlt).symm
    · exact D.frobeniusRestriction_frobeniusLiftDifference
        KR L hLK σ τ hRestriction hlt
    · exact D.finiteReciprocityValue_eq_zero_of_restriction_eq_one
        A v K L hLK ι
        (D.frobeniusRestriction_frobeniusLiftDifference
          KR L hLK σ τ hRestriction hlt)
  · left
    exact D.frobenius_eq_of_restriction_eq_of_exponent_eq
      KR L hLK hRestriction heq
  · right
    right
    let ι := D.frobeniusLiftDifference KR L hLK τ σ hgt
    refine ⟨ι, ?_, ?_, ?_⟩
    · exact (D.mul_frobeniusLiftDifference KR L hLK τ σ hgt).symm
    · exact D.frobeniusRestriction_frobeniusLiftDifference
        KR L hLK τ σ hRestriction.symm hgt
    · exact D.finiteReciprocityValue_eq_zero_of_restriction_eq_one
        A v K L hLK ι
        (D.frobeniusRestriction_frobeniusLiftDifference
          KR L hLK τ σ hRestriction.symm hgt)

end DegreeData

end liftComparison

section chosenFrobeniusLifts

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- A specified Frobenius lift of a finite Galois automorphism, chosen from
the surjectivity in the finite degree-quotient decomposition. -/
def chosenFiniteReciprocityFrobeniusLift (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (q : K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :
    D.FrobeniusElements K L hLK :=
  Classical.choose (D.frobeniusRestriction_surjective K L hLK q)

/-- The chosen finite-reciprocity Frobenius lift restricts to the prescribed Frobenius element. -/
@[simp]
theorem frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (q : K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :
    D.frobeniusRestriction K L hLK
      (D.chosenFiniteReciprocityFrobeniusLift K L hLK q) = q :=
  Classical.choose_spec (D.frobeniusRestriction_surjective K L hLK q)

end DegreeData

end chosenFrobeniusLifts

section finiteReciprocityHom

/-! Mathlib's `Rep ℤ G` forces its representation-bearing group `G` to `Type 0`. -/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The canonical candidate underlying the finite reciprocity equivalence, obtained by
choosing the finite degree-quotient decomposition lift and evaluating in the finite norm
quotient.  Lift-independence and additivity are reduced to the concrete
steps above and reciprocity multiplicativity, respectively. -/
def finiteReciprocityCandidate (D : DegreeData G) (A : Rep ℤ G)
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    Additive (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) →
      FiniteNormQuotient A K.field L hLK :=
  fun q => D.finiteReciprocityValue A v K L hLK
    (D.chosenFiniteReciprocityFrobeniusLift
      (K.toFiniteResidueAbstractField D) L hLK q.toMul)

/-- The finite reciprocity candidate evaluates a norm class through its chosen Frobenius lift. -/
@[simp]
theorem finiteReciprocityCandidate_apply (D : DegreeData G) (A : Rep ℤ G)
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) :
    D.finiteReciprocityCandidate A v K L hLK q =
      D.finiteReciprocityValue A v K L hLK
        (D.chosenFiniteReciprocityFrobeniusLift
          (K.toFiniteResidueAbstractField D) L hLK q.toMul) :=
  rfl

/-- Formula for the candidate using the fixed field of its specified
the finite degree-quotient decomposition lift. -/
theorem finiteReciprocityCandidate_eq_primeNormClass
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) :
    let KR := K.toFiniteResidueAbstractField D
    letI hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
      simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
    let σ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK q.toMul
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    letI : Finite ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) S (le_baseField S)) :=
      D.frobeniusFixedField_absoluteFinite K L hLK σ
    let Sigma : FiniteAbstractField G := ⟨S, inferInstance⟩
    D.finiteReciprocityCandidate A v K L hLK q =
      finiteNormClass A K.field L hLK
        (relativeNorm A K.field S hSK (v.chosenPrimeElement Sigma)) := by
  dsimp only
  exact D.finiteReciprocityValue_eq_primeNormClass
    A v K L hLK
      (D.chosenFiniteReciprocityFrobeniusLift
        (K.toFiniteResidueAbstractField D) L hLK q.toMul)

/-- The finite reciprocity candidate sends the zero norm class to the identity. -/
@[simp]
theorem finiteReciprocityCandidate_zero (D : DegreeData G) (A : Rep ℤ G)
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    D.finiteReciprocityCandidate A v K L hLK 0 = 0 := by
  apply D.finiteReciprocityValue_eq_zero_of_restriction_eq_one
  exact D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift
    (K.toFiniteResidueAbstractField D) L hLK
      (1 : K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)

/-- For two finite automorphisms, the chosen lift of their product and the
product of their chosen lifts have the same restriction.  Applying the
degree comparison gives exactly the remaining lift-independence obligation
in the additivity proof of the finite reciprocity equivalence. -/
theorem finiteReciprocityHom_product_lift_comparison
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (q r : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) :
    let KR := K.toFiniteResidueAbstractField D
    letI hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
      simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
    let σ₁ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK q.toMul
    let σ₂ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK r.toMul
    let σ₃ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK (q + r).toMul
    σ₃ = σ₁ * σ₂ ∨
      (∃ ι : D.FrobeniusElements KR L hLK,
        σ₁ * σ₂ = σ₃ * ι ∧
        D.frobeniusRestriction KR L hLK ι = 1 ∧
        D.finiteReciprocityValue A v K L hLK ι = 0) ∨
      (∃ ι : D.FrobeniusElements KR L hLK,
        σ₃ = (σ₁ * σ₂) * ι ∧
        D.frobeniusRestriction KR L hLK ι = 1 ∧
        D.finiteReciprocityValue A v K L hLK ι = 0) := by
  dsimp only
  apply D.finiteReciprocityHom_lift_comparison A v K L hLK
  rw [D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift,
    D.frobeniusRestriction_mul,
    D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift,
    D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift]
  rfl

/-- Once reciprocity multiplicativity supplies additivity on the Frobenius semigroup,
the degree comparison proves that the finite reciprocity value is
independent of the chosen lift.  This is the full three-case argument. -/
private theorem finiteReciprocityValue_eq_of_same_restriction_of_mul
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hmul : ∀ α β : D.FrobeniusElements
        (K.toFiniteResidueAbstractField D) L hLK,
      D.finiteReciprocityValue A v K L hLK (α * β) =
        D.finiteReciprocityValue A v K L hLK α +
          D.finiteReciprocityValue A v K L hLK β)
    (σ τ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hRestriction : D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK σ =
      D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK τ) :
    D.finiteReciprocityValue A v K L hLK σ =
      D.finiteReciprocityValue A v K L hLK τ := by
  rcases D.finiteReciprocityHom_lift_comparison A v K L hLK
      σ τ hRestriction with h | h | h
  · rw [h]
  · rcases h with ⟨ι, hτ, _, hι⟩
    rw [hτ, hmul, hι, add_zero]
  · rcases h with ⟨ι, hσ, _, hι⟩
    rw [hσ, hmul, hι, add_zero]

/-- The finite degree-quotient decomposition candidate is additive as soon as reciprocity multiplicativity
is available.  Lift-independence is invoked for the chosen lift of a
product and the product of the two chosen lifts. -/
theorem finiteReciprocityCandidate_add_of_mul
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hmul : ∀ α β : D.FrobeniusElements
        (K.toFiniteResidueAbstractField D) L hLK,
      D.finiteReciprocityValue A v K L hLK (α * β) =
        D.finiteReciprocityValue A v K L hLK α +
          D.finiteReciprocityValue A v K L hLK β)
    (q r : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) :
    D.finiteReciprocityCandidate A v K L hLK (q + r) =
      D.finiteReciprocityCandidate A v K L hLK q +
        D.finiteReciprocityCandidate A v K L hLK r := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let σ₁ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK q.toMul
  let σ₂ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK r.toMul
  let σ₃ := D.chosenFiniteReciprocityFrobeniusLift KR L hLK (q + r).toMul
  change D.finiteReciprocityValue A v K L hLK σ₃ =
    D.finiteReciprocityValue A v K L hLK σ₁ +
      D.finiteReciprocityValue A v K L hLK σ₂
  have hRestriction :
      D.frobeniusRestriction KR L hLK σ₃ =
        D.frobeniusRestriction KR L hLK (σ₁ * σ₂) := by
    dsimp [σ₁, σ₂, σ₃]
    rw [D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift,
      D.frobeniusRestriction_mul,
      D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift,
      D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift]
  calc
    D.finiteReciprocityValue A v K L hLK σ₃ =
        D.finiteReciprocityValue A v K L hLK (σ₁ * σ₂) :=
      D.finiteReciprocityValue_eq_of_same_restriction_of_mul
        A v K L hLK hmul σ₃ (σ₁ * σ₂) hRestriction
    _ = D.finiteReciprocityValue A v K L hLK σ₁ +
        D.finiteReciprocityValue A v K L hLK σ₂ := hmul σ₁ σ₂

/-- The finite reciprocity equivalence with the semigroup-additivity input isolated.  The
final theorem discharges this input directly from reciprocity multiplicativity. -/
 def finiteReciprocityHom_of_mul
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hmul : ∀ α β : D.FrobeniusElements
        (K.toFiniteResidueAbstractField D) L hLK,
      D.finiteReciprocityValue A v K L hLK (α * β) =
        D.finiteReciprocityValue A v K L hLK α +
          D.finiteReciprocityValue A v K L hLK β) :
    Additive (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) →+
      FiniteNormQuotient A K.field L hLK where
  toFun := D.finiteReciprocityCandidate A v K L hLK
  map_zero' := D.finiteReciprocityCandidate_zero A v K L hLK
  map_add' := D.finiteReciprocityCandidate_add_of_mul
    A v K L hLK hmul

/-- Evaluation of the conditional finite reciprocity homomorphism using any
Frobenius lift of the specified finite automorphism. -/
private theorem finiteReciprocityHom_of_mul_apply_of_frobeniusLift
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hmul : ∀ α β : D.FrobeniusElements
        (K.toFiniteResidueAbstractField D) L hLK,
      D.finiteReciprocityValue A v K L hLK (α * β) =
        D.finiteReciprocityValue A v K L hLK α +
          D.finiteReciprocityValue A v K L hLK β)
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK))
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hσ : D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK σ = q.toMul) :
    D.finiteReciprocityHom_of_mul A v K L hLK hmul q =
      D.finiteReciprocityValue A v K L hLK σ := by
  change D.finiteReciprocityValue A v K L hLK
      (D.chosenFiniteReciprocityFrobeniusLift
        (K.toFiniteResidueAbstractField D) L hLK q.toMul) =
    D.finiteReciprocityValue A v K L hLK σ
  apply D.finiteReciprocityValue_eq_of_same_restriction_of_mul
    A v K L hLK hmul
  rw [D.frobeniusRestriction_chosenFiniteReciprocityFrobeniusLift, hσ]

/-- Prime-norm formula for the conditional finite reciprocity equivalence map, using
an arbitrary Frobenius lift and an arbitrary prime of its fixed field. -/
private theorem finiteReciprocityHom_of_mul_apply_eq_primeNormClass
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hmul : ∀ α β : D.FrobeniusElements
        (K.toFiniteResidueAbstractField D) L hLK,
      D.finiteReciprocityValue A v K L hLK (α * β) =
        D.finiteReciprocityValue A v K L hLK α +
          D.finiteReciprocityValue A v K L hLK β)
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK))
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hσ : D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK σ = q.toMul)
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ))
    (hπ :
      let Sigma : FiniteAbstractField G :=
        { field := D.frobeniusFixedField
            (K.toFiniteResidueAbstractField D) L hLK σ
          finite := D.frobeniusFixedField_absoluteFinite K L hLK σ }
      v.IsPrimeElement Sigma π) :
    let KR := K.toFiniteResidueAbstractField D
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    D.finiteReciprocityHom_of_mul A v K L hLK hmul q =
      finiteNormClass A K.field L hLK
        (relativeNorm A K.field S hSK π) := by
  dsimp only
  rw [D.finiteReciprocityHom_of_mul_apply_of_frobeniusLift
    A v K L hLK hmul q σ hσ]
  exact D.finiteReciprocityValue_eq_primeNormClass_of_isPrime
    A v hAxiom K L hLK σ π hπ

/-- **the finite reciprocity equivalence.** The prime-norm construction descends from positive
Frobenius lifts to an additive reciprocity homomorphism on the finite Galois
group. -/
def finiteReciprocityHom
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)] :
    Additive (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) →+
      FiniteNormQuotient A K.field L hLK :=
  D.finiteReciprocityHom_of_mul A v K L hLK
    (D.finiteReciprocityValue_mul A v hAxiom K L hLK)

/-- Prime-norm evaluation formula for the finite reciprocity equivalence, using any prime
element in the fixed field of a chosen Frobenius lift. -/
theorem finiteReciprocityHom_apply_eq_primeNormClass
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK))
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (hσ : D.frobeniusRestriction
      (K.toFiniteResidueAbstractField D) L hLK σ = q.toMul)
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ))
    (hπ :
      let Sigma : FiniteAbstractField G :=
        { field := D.frobeniusFixedField
            (K.toFiniteResidueAbstractField D) L hLK σ
          finite := D.frobeniusFixedField_absoluteFinite K L hLK σ }
      v.IsPrimeElement Sigma π) :
    let KR := K.toFiniteResidueAbstractField D
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    D.finiteReciprocityHom A v hAxiom K L hLK q =
      finiteNormClass A K.field L hLK
        (relativeNorm A K.field S hSK π) := by
  exact D.finiteReciprocityHom_of_mul_apply_eq_primeNormClass
    A v hAxiom K L hLK
      (D.finiteReciprocityValue_mul A v hAxiom K L hLK)
      q σ hσ π hπ

end DegreeData

end finiteReciprocityHom

/-!
# The abstract reciprocity construction, the unramified norm-quotient equivalence

This file proves the generator calculation in the unramified case: the finite reciprocity equivalence sends arithmetic Frobenius to the prime
class.  That class generates the finite norm quotient, so the resulting
reciprocity homomorphism is promoted to an additive equivalence.
-/

noncomputable section

section unramifiedFixedFields

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- For an unramified `L / K`, the fixed field of the degree-one
Frobenius lift is itself unramified over `K`. -/
theorem unramifiedFrobenius_fixedField_isUnramified
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    (DegreeData.AbstractExtension.mk
      (D.frobeniusFixedField K L hLK
        (D.chosenUnramifiedFrobeniusLift K L hLK)) K.field
      (D.frobeniusFixedField_le K L hLK
        (D.chosenUnramifiedFrobeniusLift K L hLK))).IsUnramified D := by
  let σ := D.chosenUnramifiedFrobeniusLift K L hLK
  let S := D.frobeniusFixedField K L hLK σ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le K L hLK σ
  rw [(DegreeData.AbstractExtension.mk S K.field hSK).isUnramified_iff_inertia_le D]
  intro g hg
  have hgL : g ∈ L.toSubgroup :=
    ((DegreeData.AbstractExtension.mk L K.field hLK).isUnramified_iff_inertia_le D).1
      hUnramified hg
  exact D.fieldInertia_le_frobeniusFixedField K L hLK σ
    ⟨hgL, hg.2⟩

/-- The fixed field of the degree-one lift has degree one over `K` in the
unramified case.  This is `f_{Σ/K}=d_K(φ_K)=1` together with
`[Σ:K]=f_{Σ/K}`. -/
theorem unramifiedFrobenius_fixedField_degree
    (D : DegreeData G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [hfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    let σ := D.chosenUnramifiedFrobeniusLift K L hLK
    let S := D.frobeniusFixedField K L hLK σ
    let hSK := D.frobeniusFixedField_le K L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite K L hLK σ
    ((DegreeData.FiniteAbstractExtension.ofInclusion S K.field hSK).degree : ℕ) = 1 := by
  let σ := D.chosenUnramifiedFrobeniusLift K L hLK
  let S := D.frobeniusFixedField K L hLK σ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le K L hLK σ
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite K L hLK σ
  let E : DegreeData.FiniteAbstractExtension G :=
    DegreeData.FiniteAbstractExtension.ofInclusion S K.field hSK
  have hSUnramified :
      (DegreeData.AbstractExtension.mk S K.field hSK).IsUnramified D :=
    D.unramifiedFrobenius_fixedField_isUnramified
      K L hLK hUnramified
  calc
    (E.degree : ℕ) = (E.residueDegree D : ℕ) := by
      symm
      exact E.residueDegree_eq_degree_of_isUnramified D (by
        simpa [E, DegreeData.FiniteAbstractExtension.ofInclusion] using hSUnramified)
    _ = D.frobeniusExponent K L hLK σ :=
      D.frobeniusFixedField_residueDegreeOverBase K L hLK σ
    _ = 1 := D.chosenUnramifiedFrobeniusLift_exponent K L hLK

end DegreeData

end unramifiedFixedFields

section unramifiedReciprocity

/-! Mathlib's `Rep ℤ G` forces its representation-bearing group `G` to `Type 0`. -/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

namespace ValuationData

/-- The prime-norm calculation in the unramified norm-quotient equivalence: the prime element of
`K`, included into the fixed field of the degree-one lift, has norm equal
to the original prime element. -/
theorem unramifiedFrobenius_primeNorm
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    let KR := K.toFiniteResidueAbstractField D
    letI hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
      simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hnormal
    let σ := D.chosenUnramifiedFrobeniusLift KR L hLK
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    relativeNorm A K.field S hSK
        (fixedFieldInclusion A K.field S hSK (v.chosenPrimeElement K)) =
      v.chosenPrimeElement K := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hnormal
  let σ := D.chosenUnramifiedFrobeniusLift KR L hLK
  let : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field
        (D.frobeniusFixedField KR L hLK σ)
        (D.frobeniusFixedField_le KR L hLK σ)) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let S := D.frobeniusFixedField KR L hLK σ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le KR L hLK σ
  let E : DegreeData.FiniteAbstractExtension G :=
    DegreeData.FiniteAbstractExtension.ofInclusion S K.field hSK
  change relativeNorm A K.field S hSK
      (fixedFieldInclusion A K.field S hSK (v.chosenPrimeElement K)) =
    v.chosenPrimeElement K
  calc
    relativeNorm A K.field S hSK
        (fixedFieldInclusion A K.field S hSK (v.chosenPrimeElement K)) =
        (E.degree : ℕ) • v.chosenPrimeElement K := by
      have hnorm :=
        relativeNorm_fixedFieldInclusion A E (v.chosenPrimeElement K)
      change relativeNorm A K.field S hSK
          (fixedFieldInclusion A K.field S hSK (v.chosenPrimeElement K)) =
        (E.degree : ℕ) • v.chosenPrimeElement K at hnorm
      exact hnorm
    _ = 1 • v.chosenPrimeElement K := by
      rw [show (E.degree : ℕ) = 1 by
        have hdegree :=
          D.unramifiedFrobenius_fixedField_degree
            KR L hLK hUnramified
        change (E.degree : ℕ) = 1 at hdegree
        exact hdegree]
    _ = v.chosenPrimeElement K := one_nsmul _

/-- The included prime element is a prime element in the fixed field used
for the degree-one Frobenius lift. -/
theorem unramifiedFrobenius_includedPrime_isPrime
    (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    let KR := K.toFiniteResidueAbstractField D
    letI hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
      simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hnormal
    let σ := D.chosenUnramifiedFrobeniusLift KR L hLK
    let S := D.frobeniusFixedField KR L hLK σ
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    letI : Finite
        (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    letI : Finite ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) S (le_baseField S)) :=
      D.frobeniusFixedField_absoluteFinite K L hLK σ
    let Sigma : FiniteAbstractField G := ⟨S, inferInstance⟩
    v.IsPrimeElement Sigma
      (fixedFieldInclusion A K.field S hSK (v.chosenPrimeElement K)) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hnormal
  let σ := D.chosenUnramifiedFrobeniusLift KR L hLK
  let S := D.frobeniusFixedField KR L hLK σ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le KR L hLK σ
  let hSfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let Sigma : FiniteAbstractField G := ⟨S, hSabsolute⟩
  let ES : FiniteAbstractFieldExtension G :=
    { field := Sigma
      base := K
      below := hSK
      finiteQuotient := hSfinite }
  have hES : ES.IsUnramified D := by
    have hunramified :=
      D.unramifiedFrobenius_fixedField_isUnramified KR L hLK hUnramified
    change ES.IsUnramified D at hunramified
    exact hunramified
  exact v.prime_of_unramified ES hES
    (v.chosenPrimeElement K) (v.chosenPrimeElement_isPrime K)

/-- The last generator-and-order argument in the unramified norm-quotient equivalence.  Any
homomorphism which sends the arithmetic Frobenius generator to the prime
class is bijective: the prime class generates the norm quotient, and both
finite groups have order `[L : K]`. -/
theorem unramifiedReciprocity_bijective_of_generator
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (f : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) →+
      FiniteNormQuotient A K.field L hLK)
    (hf : f (Additive.ofMul (D.unramifiedFrobenius
        (K.toFiniteResidueAbstractField D) L hLK)) =
      finiteNormClass A K.field L hLK (v.chosenPrimeElement K)) :
    Function.Bijective f := by
  let e := v.unramifiedReciprocity_valuationEquiv
    hAxiom K L hLK hUnramified
  let E : FiniteAbstractFieldExtension G :=
    FiniteAbstractFieldExtension.ofInclusion L K hLK
  let : NeZero (E.degree : ℕ) := ⟨E.degree.property.ne'⟩
  let : Finite (FiniteNormQuotient A K.field L hLK) :=
    Finite.of_equiv (ZMod (E.degree : ℕ)) e.symm
  have hsurj : Function.Surjective f := by
    rw [← AddMonoidHom.range_eq_top]
    apply top_unique
    rw [← v.primeClass_zmultiples_eq_top hAxiom K L hLK
      hUnramified (v.chosenPrimeElement K) (v.chosenPrimeElement_isPrime K)]
    rw [AddSubgroup.zmultiples_le]
    exact ⟨Additive.ofMul (D.unramifiedFrobenius
      (K.toFiniteResidueAbstractField D) L hLK), hf⟩
  apply (Nat.bijective_iff_surjective_and_card f).2
  refine ⟨hsurj, ?_⟩
  calc
    Nat.card (Additive
        (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) =
        Nat.card
          (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) :=
      Nat.card_congr Additive.toMul
    _ = (extensionSubgroup K.field L hLK).index :=
      (Subgroup.index_eq_card _).symm
    _ = (E.degree : ℕ) := by
      exact E.toFiniteAbstractExtension.extensionSubgroup_index_eq_degree
    _ = Nat.card (ZMod (E.degree : ℕ)) :=
      (Nat.card_zmod _).symm
    _ = Nat.card (FiniteNormQuotient A K.field L hLK) :=
      (Nat.card_congr e.toEquiv).symm

/-- Additive-equivalence form of the generator criterion for the unramified norm-quotient equivalence.  This is useful independently of the particular construction of the
reciprocity homomorphism: a homomorphism with the required Frobenius value
is canonically promoted to an equivalence. -/
noncomputable def unramifiedReciprocity_equiv_of_generator
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (f : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) →+
      FiniteNormQuotient A K.field L hLK)
    (hf : f (Additive.ofMul (D.unramifiedFrobenius
        (K.toFiniteResidueAbstractField D) L hLK)) =
      finiteNormClass A K.field L hLK (v.chosenPrimeElement K)) :
    Additive (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) ≃+
      FiniteNormQuotient A K.field L hLK :=
  AddEquiv.ofBijective f
    (v.unramifiedReciprocity_bijective_of_generator hAxiom
      K L hLK hUnramified f hf)

/-- The generator-dependent unramified reciprocity equivalence has the expected
value on each class. -/
@[simp]
theorem unramifiedReciprocity_equiv_of_generator_apply
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (f : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) →+
      FiniteNormQuotient A K.field L hLK)
    (hf : f (Additive.ofMul (D.unramifiedFrobenius
        (K.toFiniteResidueAbstractField D) L hLK)) =
      finiteNormClass A K.field L hLK (v.chosenPrimeElement K))
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) :
    v.unramifiedReciprocity_equiv_of_generator hAxiom K L hLK
      hUnramified f hf q = f q :=
  rfl

/-- The finite reciprocity equivalence sends arithmetic Frobenius to the class of a prime
element when `L / K` is unramified.  This is the generator calculation. -/
theorem unramifiedReciprocity_frobenius_image
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    D.finiteReciprocityHom A v hAxiom K L hLK
        (Additive.ofMul (D.unramifiedFrobenius
          (K.toFiniteResidueAbstractField D) L hLK)) =
      finiteNormClass A K.field L hLK (v.chosenPrimeElement K) := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hnormal
  let σ := D.chosenUnramifiedFrobeniusLift KR L hLK
  let S := D.frobeniusFixedField KR L hLK σ
  let hSK := D.frobeniusFixedField_le KR L hLK σ
  let hSfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let Sigma : FiniteAbstractField G := ⟨S, hSabsolute⟩
  let π : ambientFixedAddSubgroup A S :=
    fixedFieldInclusion A K.field S hSK (v.chosenPrimeElement K)
  have hπ : v.IsPrimeElement Sigma π := by
    simpa [σ, S, hSK, π] using
      v.unramifiedFrobenius_includedPrime_isPrime K L hLK hUnramified
  rw [D.finiteReciprocityHom_apply_eq_primeNormClass
    A v hAxiom K L hLK
      (Additive.ofMul (D.unramifiedFrobenius KR L hLK)) σ
      (by rfl) π hπ]
  rw [show relativeNorm A K.field S hSK π = v.chosenPrimeElement K by
    simpa [σ, S, hSK, π] using
      v.unramifiedFrobenius_primeNorm K L hLK hUnramified]

/-- **the unramified norm-quotient equivalence.** For a finite unramified Galois extension, the
reciprocity homomorphism of the finite reciprocity equivalence is an additive equivalence. -/
noncomputable def unramifiedReciprocityEquiv
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D) :
    Additive (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK) ≃+
      FiniteNormQuotient A K.field L hLK :=
  v.unramifiedReciprocity_equiv_of_generator hAxiom K L hLK hUnramified
    (D.finiteReciprocityHom A v hAxiom K L hLK)
    (v.unramifiedReciprocity_frobenius_image hAxiom
      K L hLK hUnramified)

/-- The canonical unramified reciprocity equivalence evaluates by the normalized valuation class. -/
@[simp]
theorem unramifiedReciprocityEquiv_apply
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hnormal : (extensionSubgroup K.field L hLK).Normal]
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (hUnramified :
      (DegreeData.AbstractExtension.mk L K.field hLK).IsUnramified D)
    (q : Additive
      (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)) :
    v.unramifiedReciprocityEquiv hAxiom K L hLK hUnramified q =
      D.finiteReciprocityHom A v hAxiom K L hLK q :=
  rfl

end ValuationData
end unramifiedReciprocity
end
end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.All
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Multiplicativity of the abstract reciprocity map

This aggregate exposes the construction proving that the abstract reciprocity
map respects multiplication.
-/

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.DoubleCosetOrbitGeometry
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# Orbit quotients and double-coset geometry

This module contains the group-theoretic geometry used by the transfer formula:
orbit quotients of coset spaces, inversion of double cosets, transport along
surjective equivariant maps, and replacement of a cyclic subgroup by its
topological closure.  It has no class-formation or field-theoretic input.
-/

universe u

namespace ClassFormation

noncomputable section

open MulAction

/-- Orbits of `S` on `Q/H` are the double cosets `S \\ Q / H`.
This makes the indexing set in Mathlib's transfer formula literally the
double-coset set used by the abstract class-field construction. -/
noncomputable def orbitQuotientEquivDoubleCoset
    {Q : Type u} [Group Q] (S H : Subgroup Q) :
    Quotient (orbitRel S (Q ⧸ H)) ≃
      DoubleCoset.Quotient (S : Set Q) (H : Set Q) where
  toFun z := Quotient.liftOn' z
    (fun q => DoubleCoset.mk S H q.out) (by
      intro q₁ q₂ hq
      rw [orbitRel_apply, mem_orbit_iff] at hq
      obtain ⟨s, hs⟩ := hq
      symm
      apply DoubleCoset.eq.mpr
      have hcoset :
          (QuotientGroup.mk q₁.out : Q ⧸ H) =
            QuotientGroup.mk (s.1 * q₂.out) := by
        calc
          QuotientGroup.mk q₁.out = q₁ := Quotient.out_eq' q₁
          _ = s • q₂ := hs.symm
          _ = s • (QuotientGroup.mk q₂.out : Q ⧸ H) :=
            congrArg (s • ·) (Quotient.out_eq' q₂).symm
          _ = QuotientGroup.mk (s.1 * q₂.out) := rfl
      have hh : q₁.out⁻¹ * (s.1 * q₂.out) ∈ H :=
        QuotientGroup.eq.mp hcoset
      refine ⟨s.1, s.2, (q₁.out⁻¹ * (s.1 * q₂.out))⁻¹,
        H.inv_mem hh, ?_⟩
      simp [mul_assoc])
  invFun z := Quotient.liftOn' z
    (fun x => Quotient.mk'' (QuotientGroup.mk x : Q ⧸ H)) (by
      intro x y hxy
      rw [DoubleCoset.rel_iff] at hxy
      obtain ⟨s, hs, h, hh, rfl⟩ := hxy
      apply Quotient.eq''.mpr
      rw [orbitRel_apply, mem_orbit_iff]
      refine ⟨⟨s⁻¹, S.inv_mem hs⟩, ?_⟩
      apply QuotientGroup.eq.mpr
      simpa [mul_assoc] using hh)
  left_inv z := by
    refine Quotient.inductionOn' z ?_
    intro q
    change Quotient.mk'' (QuotientGroup.mk q.out : Q ⧸ H) = Quotient.mk'' q
    exact congrArg Quotient.mk'' (Quotient.out_eq' q)
  right_inv z := by
    refine Quotient.inductionOn' z ?_
    intro x
    change DoubleCoset.mk S H (Quotient.out
      (QuotientGroup.mk x : Q ⧸ H)) = DoubleCoset.mk S H x
    apply DoubleCoset.eq.mpr
    have hh : (Quotient.out (QuotientGroup.mk x : Q ⧸ H))⁻¹ * x ∈ H :=
      QuotientGroup.leftRel_apply.mp
        (Quotient.exact' (Quotient.out_eq' (QuotientGroup.mk x : Q ⧸ H)))
    exact ⟨1, S.one_mem,
      (Quotient.out (QuotientGroup.mk x : Q ⧸ H))⁻¹ * x,
      hh, by simp⟩

/-- The orbit-to-double-coset equivalence sends the orbit represented by
`x` to its double coset.  This exposes that the definition is independent
of the representative selected by `Quotient.out`. -/
@[simp]
theorem orbitQuotientEquivDoubleCoset_mk
    {Q : Type u} [Group Q] (S H : Subgroup Q) (x : Q) :
    orbitQuotientEquivDoubleCoset S H
        (Quotient.mk'' (QuotientGroup.mk x : Q ⧸ H)) =
      DoubleCoset.mk S H x := by
  change DoubleCoset.mk S H
      (Quotient.out (QuotientGroup.mk x : Q ⧸ H)) =
    DoubleCoset.mk S H x
  apply DoubleCoset.eq.mpr
  have hh :
      (Quotient.out (QuotientGroup.mk x : Q ⧸ H))⁻¹ * x ∈ H :=
    QuotientGroup.leftRel_apply.mp
      (Quotient.exact'
        (Quotient.out_eq' (QuotientGroup.mk x : Q ⧸ H)))
  exact ⟨1, S.one_mem,
    (Quotient.out (QuotientGroup.mk x : Q ⧸ H))⁻¹ * x,
    hh, by simp⟩

/-- The inverse double-coset equivalence sends a represented double coset
to the corresponding represented orbit. -/
@[simp]
theorem orbitQuotientEquivDoubleCoset_symm_mk
    {Q : Type u} [Group Q] (S H : Subgroup Q) (x : Q) :
    (orbitQuotientEquivDoubleCoset S H).symm (DoubleCoset.mk S H x) =
      Quotient.mk'' (QuotientGroup.mk x : Q ⧸ H) :=
  rfl

/-- Inversion exchanges the two sides of a double-coset space. -/
noncomputable def doubleCosetInversionEquiv
    {Q : Type u} [Group Q] (S H : Subgroup Q) :
    DoubleCoset.Quotient (S : Set Q) (H : Set Q) ≃
      DoubleCoset.Quotient (H : Set Q) (S : Set Q) where
  toFun z := Quotient.liftOn' z
    (fun x => DoubleCoset.mk H S x⁻¹) (by
      intro x y hxy
      rw [DoubleCoset.rel_iff] at hxy
      obtain ⟨s, hs, h, hh, rfl⟩ := hxy
      apply DoubleCoset.eq.mpr
      exact ⟨h⁻¹, H.inv_mem hh, s⁻¹, S.inv_mem hs,
        by simp [mul_assoc]⟩)
  invFun z := Quotient.liftOn' z
    (fun x => DoubleCoset.mk S H x⁻¹) (by
      intro x y hxy
      rw [DoubleCoset.rel_iff] at hxy
      obtain ⟨h, hh, s, hs, rfl⟩ := hxy
      apply DoubleCoset.eq.mpr
      exact ⟨s⁻¹, S.inv_mem hs, h⁻¹, H.inv_mem hh,
        by simp [mul_assoc]⟩)
  left_inv z := by
    refine Quotient.inductionOn' z ?_
    intro x
    change DoubleCoset.mk S H (x⁻¹)⁻¹ = DoubleCoset.mk S H x
    rw [inv_inv]
  right_inv z := by
    refine Quotient.inductionOn' z ?_
    intro x
    change DoubleCoset.mk H S (x⁻¹)⁻¹ = DoubleCoset.mk H S x
    rw [inv_inv]

/-- Orbit sets on the two quotient spaces are exchanged by inversion.
This is the reindexing between the transfer and norm double-coset
decompositions in the proof of transfer--norm naturality. -/
noncomputable def orbitQuotientSwapEquiv
    {Q : Type u} [Group Q] (S H : Subgroup Q) :
    Quotient (orbitRel S (Q ⧸ H)) ≃
      Quotient (orbitRel H (Q ⧸ S)) :=
  (orbitQuotientEquivDoubleCoset S H).trans
    ((doubleCosetInversionEquiv S H).trans
      (orbitQuotientEquivDoubleCoset H S).symm)

/-- The double-coset swap sends the orbit represented by `x` to the orbit
represented by `x⁻¹`; this proposition records that fact independently of
the representatives selected by `Quotient.out`. -/
@[simp]
theorem orbitQuotientSwapEquiv_mk
    {Q : Type u} [Group Q] (S H : Subgroup Q) (x : Q) :
    orbitQuotientSwapEquiv S H
        (Quotient.mk'' (QuotientGroup.mk x : Q ⧸ H)) =
      Quotient.mk'' (QuotientGroup.mk x⁻¹ : Q ⧸ S) := by
  change (orbitQuotientEquivDoubleCoset H S).symm
      (doubleCosetInversionEquiv S H
        (orbitQuotientEquivDoubleCoset S H
          (Quotient.mk'' (QuotientGroup.mk x : Q ⧸ H)))) = _
  unfold orbitQuotientEquivDoubleCoset doubleCosetInversionEquiv
  simp only [Equiv.coe_fn_mk, Quotient.liftOn'_mk'', Equiv.coe_fn_symm_mk]
  let u : Q := Quotient.out (QuotientGroup.mk x : Q ⧸ H)
  have hu : u⁻¹ * x ∈ H := by
    apply QuotientGroup.eq.mp
    exact Quotient.out_eq' (QuotientGroup.mk x : Q ⧸ H)
  apply Quotient.sound'
  rw [orbitRel_apply, mem_orbit_iff]
  refine ⟨⟨u⁻¹ * x, hu⟩, ?_⟩
  change QuotientGroup.mk ((u⁻¹ * x) * x⁻¹) =
    (QuotientGroup.mk u⁻¹ : Q ⧸ S)
  simp [mul_assoc]

/-- A surjective homomorphism and an equivariant equivalence of the acted-on
sets induce an equivalence of orbit sets. -/
noncomputable def orbitQuotientEquivOfSurjectiveEquivariant
    {M : Type*} {N : Type*} {X : Type*} {Y : Type*} [Group M] [Group N]
    [MulAction M X] [MulAction N Y]
    (f : M →* N) (hf : Function.Surjective f) (e : X ≃ Y)
    (he : ∀ (m : M) (x : X), e (m • x) = f m • e x) :
    Quotient (orbitRel M X) ≃ Quotient (orbitRel N Y) :=
  { toFun := Quotient.map' e (by
      intro x y hxy
      rw [orbitRel_apply, mem_orbit_iff] at hxy ⊢
      obtain ⟨m, hm⟩ := hxy
      exact ⟨f m, (he m y).symm.trans (congrArg e hm)⟩)
    invFun := Quotient.map' e.symm (by
      intro x y hxy
      rw [orbitRel_apply, mem_orbit_iff] at hxy ⊢
      obtain ⟨n, hn⟩ := hxy
      obtain ⟨m, rfl⟩ := hf n
      refine ⟨m, ?_⟩
      apply e.injective
      rw [he, e.apply_symm_apply, e.apply_symm_apply]
      exact hn)
    left_inv := by
      intro q
      refine Quotient.inductionOn' q ?_
      intro x
      change Quotient.mk'' (e.symm (e x)) = Quotient.mk'' x
      rw [e.symm_apply_apply]
    right_inv := by
      intro q
      refine Quotient.inductionOn' q ?_
      intro y
      change Quotient.mk'' (e (e.symm y)) = Quotient.mk'' y
      rw [e.apply_symm_apply] }

/-- The orbit-quotient equivalence sends a represented orbit to the image representative. -/
@[simp]
theorem orbitQuotientEquivOfSurjectiveEquivariant_mk
    {M : Type*} {N : Type*} {X : Type*} {Y : Type*} [Group M] [Group N]
    [MulAction M X] [MulAction N Y]
    (f : M →* N) (hf : Function.Surjective f) (e : X ≃ Y)
    (he : ∀ (m : M) (x : X), e (m • x) = f m • e x) (x : X) :
    orbitQuotientEquivOfSurjectiveEquivariant f hf e he
        (Quotient.mk'' x) = Quotient.mk'' (e x) :=
  rfl

/-- The inverse orbit-quotient equivalence lifts a representative to its source orbit. -/
@[simp]
theorem orbitQuotientEquivOfSurjectiveEquivariant_symm_mk
    {M : Type*} {N : Type*} {X : Type*} {Y : Type*} [Group M] [Group N]
    [MulAction M X] [MulAction N Y]
    (f : M →* N) (hf : Function.Surjective f) (e : X ≃ Y)
    (he : ∀ (m : M) (x : X), e (m • x) = f m • e x) (y : Y) :
    (orbitQuotientEquivOfSurjectiveEquivariant f hf e he).symm
        (Quotient.mk'' y) = Quotient.mk'' (e.symm y) :=
  rfl

/-- A group equivalence transports left cosets along the image of a
subgroup; no normality hypothesis is required. -/
noncomputable def leftCosetEquivOfMulEquiv
    {Q : Type*} {R : Type*} [Group Q] [Group R]
    (e : Q ≃* R) (S : Subgroup Q) :
    Q ⧸ S ≃ R ⧸ S.map e.toMonoidHom where
  toFun := Quotient.map' e (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    exact ⟨x⁻¹ * y, hxy, by simp⟩)
  invFun := Quotient.map' e.symm (by
    intro x y hxy
    rw [QuotientGroup.leftRel_apply] at hxy ⊢
    obtain ⟨z, hz, heq⟩ := hxy
    have hzEq : e.symm (x⁻¹ * y) = z := by
      rw [← heq]
      simp
    have hxyEq : (e.symm x)⁻¹ * e.symm y = z := by
      calc
        (e.symm x)⁻¹ * e.symm y = e.symm (x⁻¹ * y) := by simp
        _ = z := hzEq
    rw [hxyEq]
    exact hz)
  left_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change QuotientGroup.mk (e.symm (e x)) = QuotientGroup.mk x
    rw [e.symm_apply_apply]
  right_inv q := by
    refine Quotient.inductionOn' q ?_
    intro x
    change QuotientGroup.mk (e (e.symm x)) = QuotientGroup.mk x
    rw [e.apply_symm_apply]

/-- A multiplicative equivalence transports a left-coset representative as expected. -/
@[simp]
theorem leftCosetEquivOfMulEquiv_mk
    {Q : Type*} {R : Type*} [Group Q] [Group R]
    (e : Q ≃* R) (S : Subgroup Q) (x : Q) :
    leftCosetEquivOfMulEquiv e S (QuotientGroup.mk x) =
      QuotientGroup.mk (e x) :=
  rfl

/-- Closing a cyclic subgroup does not change its double cosets against a
closed finite-index subgroup.  This is the density/open-subgroup step which
passes from the algebraic powers of a Frobenius to its closed procyclic
subgroup in the classical argument. -/
theorem doubleCoset_closedCyclic_eq
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (H : Subgroup Q) [H.FiniteIndex] (hHclosed : IsClosed (H : Set Q))
    (g x y : Q) :
    DoubleCoset.mk H (Subgroup.zpowers g) x =
        DoubleCoset.mk H (Subgroup.zpowers g) y ↔
      DoubleCoset.mk H
          (closedSubgroupGenerated ({g} : Set Q)).toSubgroup x =
        DoubleCoset.mk H
          (closedSubgroupGenerated ({g} : Set Q)).toSubgroup y := by
  let C := (closedSubgroupGenerated ({g} : Set Q)).toSubgroup
  have hzC : Subgroup.zpowers g ≤ C := by
    rw [Subgroup.zpowers_eq_closure]
    exact Subgroup.le_topologicalClosure _
  constructor
  · intro hxy
    rw [DoubleCoset.eq] at hxy ⊢
    obtain ⟨h, hh, s, hs, hsxy⟩ := hxy
    exact ⟨h, hh, s, hzC hs, hsxy⟩
  · intro hxy
    rw [DoubleCoset.eq] at hxy ⊢
    obtain ⟨h, hh, c, hc, rfl⟩ := hxy
    have hcclosure : c ∈ closure
        ((Subgroup.zpowers g : Subgroup Q) : Set Q) := by
      rw [Subgroup.zpowers_eq_closure]
      rw [← Subgroup.topologicalClosure_coe]
      change c ∈
        ((Subgroup.closure ({g} : Set Q)).topologicalClosure : Set Q) at hc
      exact hc
    let U : Set Q :=
      (fun s : Q => x * c * s⁻¹ * x⁻¹) ⁻¹' (H : Set Q)
    have hUopen : IsOpen U := by
      apply (((continuous_const.mul continuous_inv).mul
        continuous_const).isOpen_preimage (H : Set Q))
      exact H.isOpen_of_isClosed_of_finiteIndex hHclosed
    have hcU : c ∈ U := by
      change x * c * c⁻¹ * x⁻¹ ∈ H
      simp [mul_assoc]
    obtain ⟨s, hsU, hs⟩ :=
      (mem_closure_iff.mp hcclosure U hUopen hcU)
    have hsH : x * c * s⁻¹ * x⁻¹ ∈ H := hsU
    refine ⟨h * (x * c * s⁻¹ * x⁻¹), H.mul_mem hh hsH,
      s, hs, ?_⟩
    simp [mul_assoc]

/-- Double-coset equivalence induced by the preceding density argument. -/
noncomputable def doubleCosetClosedCyclicEquiv
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (H : Subgroup Q) [H.FiniteIndex] (hHclosed : IsClosed (H : Set Q))
    (g : Q) :
    DoubleCoset.Quotient (H : Set Q) (Subgroup.zpowers g : Set Q) ≃
      DoubleCoset.Quotient (H : Set Q)
        ((closedSubgroupGenerated ({g} : Set Q)).toSubgroup : Set Q) where
  toFun z := Quotient.liftOn' z
    (fun x => DoubleCoset.mk H
      (closedSubgroupGenerated ({g} : Set Q)).toSubgroup x)
    (fun x y hxy =>
      (doubleCoset_closedCyclic_eq H hHclosed g x y).mp
        (Quotient.sound' hxy))
  invFun z := Quotient.liftOn' z
    (fun x => DoubleCoset.mk H (Subgroup.zpowers g) x)
    (fun x y hxy =>
      (doubleCoset_closedCyclic_eq H hHclosed g x y).mpr
        (Quotient.sound' hxy))
  left_inv z := by
    refine Quotient.inductionOn' z ?_
    intro x
    rfl
  right_inv z := by
    refine Quotient.inductionOn' z ?_
    intro x
    rfl

/-- On orbit sets, replacing the powers of a Frobenius by their closure is
an equivalence whenever the subgroup acting on the other side has finite
index and is closed. -/
noncomputable def orbitQuotientClosedCyclicEquiv
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (H : Subgroup Q) [H.FiniteIndex] (hHclosed : IsClosed (H : Set Q))
    (g : Q) :
    Quotient (orbitRel H (Q ⧸ Subgroup.zpowers g)) ≃
      Quotient (orbitRel H
        (Q ⧸ (closedSubgroupGenerated ({g} : Set Q)).toSubgroup)) :=
  (orbitQuotientEquivDoubleCoset H (Subgroup.zpowers g)).trans
    ((doubleCosetClosedCyclicEquiv H hHclosed g).trans
      (orbitQuotientEquivDoubleCoset H
        (closedSubgroupGenerated ({g} : Set Q)).toSubgroup).symm)

/-- Passing from the powers of `g` to their closure preserves the orbit
represented by every literal group element. -/
@[simp]
theorem orbitQuotientClosedCyclicEquiv_mk
    {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (H : Subgroup Q) [H.FiniteIndex] (hHclosed : IsClosed (H : Set Q))
    (g x : Q) :
    orbitQuotientClosedCyclicEquiv H hHclosed g
        (Quotient.mk'' (QuotientGroup.mk x : Q ⧸ Subgroup.zpowers g)) =
      Quotient.mk'' (QuotientGroup.mk x :
        Q ⧸ (closedSubgroupGenerated ({g} : Set Q)).toSubgroup) := by
  let C := (closedSubgroupGenerated ({g} : Set Q)).toSubgroup
  change (orbitQuotientEquivDoubleCoset H C).symm
      (doubleCosetClosedCyclicEquiv H hHclosed g
        (orbitQuotientEquivDoubleCoset H (Subgroup.zpowers g)
          (Quotient.mk''
            (QuotientGroup.mk x : Q ⧸ Subgroup.zpowers g)))) = _
  unfold orbitQuotientEquivDoubleCoset doubleCosetClosedCyclicEquiv
  simp only [Equiv.coe_fn_mk, Quotient.liftOn'_mk'', Equiv.coe_fn_symm_mk]
  let a := Quotient.out (QuotientGroup.mk x : Q ⧸ Subgroup.zpowers g)
  have ha : a⁻¹ * x ∈ Subgroup.zpowers g :=
    QuotientGroup.leftRel_apply.mp
      (Quotient.exact' (Quotient.out_eq'
        (QuotientGroup.mk x : Q ⧸ Subgroup.zpowers g)))
  have haC : a⁻¹ * x ∈ C := by
    apply Subgroup.le_topologicalClosure _
    simpa [Subgroup.zpowers_eq_closure] using ha
  apply congrArg Quotient.mk''
  apply QuotientGroup.eq.mpr
  exact haC

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.TransferNaturality
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace ClassFormation

/-!
# Naturality of transfer under a quotient

This file supplies the group-theoretic source used in transfer--norm naturality. If a surjection
has kernel contained in a finite-index subgroup, it identifies the two left-coset spaces and
transfer commutes with the induced maps on abelianizations.
-/

noncomputable section

open Function
open scoped Pointwise

variable {P : Type*} {Q : Type*} [Group P] [Group Q]

/-- A surjection identifies left cosets of `H` with left cosets of its image
when its kernel is contained in `H`. -/
noncomputable def leftCosetEquivMapOfSurjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) :
    P ⧸ H ≃ Q ⧸ H.map f := by
  let mapCoset : P ⧸ H → Q ⧸ H.map f :=
    Quotient.map' f fun x y hxy => by
      rw [QuotientGroup.leftRel_apply]
      rw [← f.map_inv, ← f.map_mul]
      exact ⟨x⁻¹ * y, (QuotientGroup.leftRel_apply).1 hxy, rfl⟩
  apply Equiv.ofBijective mapCoset
  constructor
  · refine Quotient.ind' fun x => ?_
    refine Quotient.ind' fun y hxy => ?_
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply]
    have hrel : QuotientGroup.leftRel (H.map f) (f x) (f y) :=
      Quotient.eq''.1 hxy
    have hmap : f (x⁻¹ * y) ∈ H.map f := by
      rw [f.map_mul, f.map_inv]
      exact (QuotientGroup.leftRel_apply).1 hrel
    have hcomap : x⁻¹ * y ∈ (H.map f).comap f := hmap
    rwa [Subgroup.comap_map_eq_self hker] at hcomap
  · refine Quotient.ind' fun q => ?_
    obtain ⟨p, rfl⟩ := hf q
    exact ⟨QuotientGroup.mk p, rfl⟩

/--
Establishes the identity `leftCosetEquivMapOfSurjective f hf H hker (QuotientGroup.mk p) =
QuotientGroup.mk (f p)`.
-/
@[simp]
theorem leftCosetEquivMapOfSurjective_mk
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) (p : P) :
    leftCosetEquivMapOfSurjective f hf H hker (QuotientGroup.mk p) =
      QuotientGroup.mk (f p) :=
  rfl

/--
Establishes the identity `leftCosetEquivMapOfSurjective f hf H hker (p • q) = f p •
leftCosetEquivMapOfSurjective f hf H hker q`.
-/
@[simp]
theorem leftCosetEquivMapOfSurjective_smul
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (p : P) (q : P ⧸ H) :
    leftCosetEquivMapOfSurjective f hf H hker (p • q) =
      f p • leftCosetEquivMapOfSurjective f hf H hker q := by
  refine Quotient.inductionOn' q ?_
  intro x
  simp only [MulAction.Quotient.smul_mk, leftCosetEquivMapOfSurjective_mk,
    smul_eq_mul, map_mul]

/-- A left transversal descends along the same quotient map.  It is built
from the induced equivalence of left-coset spaces, so its chosen
representatives are literally the images of the original representatives. -/
noncomputable def leftTransversalMapOfSurjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) : (H.map f).LeftTransversal := by
  let e := leftCosetEquivMapOfSurjective f hf H hker
  let u : Q ⧸ H.map f → Q := fun q =>
    f (T.2.leftQuotientEquiv (e.symm q) : P)
  have hu (q : Q ⧸ H.map f) : (u q : Q ⧸ H.map f) = q := by
    change e (QuotientGroup.mk
      (T.2.leftQuotientEquiv (e.symm q) : P)) = q
    have hrep : QuotientGroup.mk
        (T.2.leftQuotientEquiv (e.symm q) : P) = e.symm q :=
      T.2.quotientGroupMk_leftQuotientEquiv (e.symm q)
    exact (congrArg e hrep).trans (e.apply_symm_apply q)
  exact ⟨Set.range u, Subgroup.isComplement_range_left hu⟩

/--
The defining evaluation formula for `leftTransversalMapOfSurjective` is
`((leftTransversalMapOfSurjective f hf H hker T).2.leftQuotientEquiv q : Q) = f
(T.2.leftQuotientEquiv ((leftCosetEquivMapOfSurjective f hf H hker).symm q) : P)`.
-/
@[simp]
theorem leftTransversalMapOfSurjective_apply
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) (q : Q ⧸ H.map f) :
    ((leftTransversalMapOfSurjective f hf H hker T).2.leftQuotientEquiv q : Q) =
      f (T.2.leftQuotientEquiv
        ((leftCosetEquivMapOfSurjective f hf H hker).symm q) : P) := by
  let e := leftCosetEquivMapOfSurjective f hf H hker
  let u : Q ⧸ H.map f → Q := fun r =>
    f (T.2.leftQuotientEquiv (e.symm r) : P)
  have hu (r : Q ⧸ H.map f) : (u r : Q ⧸ H.map f) = r := by
    change e (QuotientGroup.mk
      (T.2.leftQuotientEquiv (e.symm r) : P)) = r
    have hrep : QuotientGroup.mk
        (T.2.leftQuotientEquiv (e.symm r) : P) = e.symm r :=
      T.2.quotientGroupMk_leftQuotientEquiv (e.symm r)
    exact (congrArg e hrep).trans (e.apply_symm_apply r)
  change ((Subgroup.isComplement_range_left hu).leftQuotientEquiv q : Q) = u q
  exact Subgroup.IsComplement.leftQuotientEquiv_apply hu q

private theorem leftQuotientEquiv_mk_of_mem
    (H : Subgroup P) (T : H.LeftTransversal) (p : P)
    (hp : p ∈ (T : Set P)) :
    (T.2.leftQuotientEquiv (QuotientGroup.mk p) : P) = p := by
  have heq : T.2.leftQuotientEquiv (QuotientGroup.mk p) =
      (⟨p, hp⟩ : (T : Set P)) := by
    apply T.2.leftQuotientEquiv.symm.injective
    rw [T.2.leftQuotientEquiv.symm_apply_apply]
    rfl
  exact congrArg Subtype.val heq

private theorem mem_leftTransversalMapOfSurjective_iff
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) (q : Q) :
    q ∈ (leftTransversalMapOfSurjective f hf H hker T : Set Q) ↔
      ∃ p ∈ (T : Set P), f p = q := by
  let e := leftCosetEquivMapOfSurjective f hf H hker
  change q ∈ Set.range (fun r : Q ⧸ H.map f =>
      f (T.2.leftQuotientEquiv (e.symm r) : P)) ↔ _
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨T.2.leftQuotientEquiv (e.symm r),
      (T.2.leftQuotientEquiv (e.symm r)).2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨e (QuotientGroup.mk p), ?_⟩
    change f (T.2.leftQuotientEquiv
      (e.symm (e (QuotientGroup.mk p))) : P) = f p
    rw [e.symm_apply_apply, leftQuotientEquiv_mk_of_mem H T p hp]

private theorem leftTransversalMapOfSurjective_smul
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H)
    (T : H.LeftTransversal) (p : P) :
    leftTransversalMapOfSurjective f hf H hker (p • T) =
      f p • leftTransversalMapOfSurjective f hf H hker T := by
  apply Subtype.ext
  ext q
  rw [mem_leftTransversalMapOfSurjective_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, rfl⟩ := Set.mem_smul_set.mp hx
    have hft := (mem_leftTransversalMapOfSurjective_iff
      f hf H hker T (f t)).2
      ⟨t, ht, rfl⟩
    rw [smul_eq_mul, map_mul]
    change f p * f t ∈
      (f p • (leftTransversalMapOfSurjective f hf H hker T : Set Q) : Set Q)
    exact Set.smul_mem_smul_set hft
  · intro hq
    obtain ⟨t, ht, hpt⟩ := Set.mem_smul_set.mp hq
    subst q
    obtain ⟨x, hx, hfx⟩ :=
      (mem_leftTransversalMapOfSurjective_iff
        f hf H hker T t).1 ht
    refine ⟨p * x, Set.smul_mem_smul_set (a := p) hx, ?_⟩
    simp [map_mul, hfx]

private theorem leftTransversals_diff_natural_of_surjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) [H.FiniteIndex]
    (S T : H.LeftTransversal) :
    let J := H.map f
    letI : J.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
      exact Subgroup.FiniteIndex.index_ne_zero
    Group.Abelianization.map (f.subgroupMap H)
        (Subgroup.leftTransversals.diff
          (Group.Abelianization.of : H →* Group.Abelianization H) S T) =
      Subgroup.leftTransversals.diff
        (Group.Abelianization.of : J →* Group.Abelianization J)
        (leftTransversalMapOfSurjective f hf H hker S)
        (leftTransversalMapOfSurjective f hf H hker T) := by
  dsimp only
  let : (H.map f).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
    exact Subgroup.FiniteIndex.index_ne_zero
  classical
  let : Fintype (P ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let : Fintype (Q ⧸ H.map f) :=
    (H.map f).fintypeQuotientOfFiniteIndex
  let e := leftCosetEquivMapOfSurjective f hf H hker
  simp only [Subgroup.leftTransversals.diff, map_prod,
    Group.Abelianization.map_of, leftTransversalMapOfSurjective_apply]
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro q _
  apply congrArg Group.Abelianization.of
  apply Subtype.ext
  simp [e]

/-- Transfer is natural for a surjective homomorphism whose kernel is
contained in the finite-index subgroup.  Both transfer maps are Mathlib's
actual `MonoidHom.transfer`; the proof descends an arbitrary left
transversal and compares the defining products term by term. -/
theorem abelianization_transfer_natural_of_surjective
    (f : P →* Q) (hf : Function.Surjective f)
    (H : Subgroup P) (hker : f.ker ≤ H) [H.FiniteIndex] :
    let J := H.map f
    letI : J.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
      exact Subgroup.FiniteIndex.index_ne_zero
    (Group.Abelianization.map (f.subgroupMap H)).comp
        (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : H →* Group.Abelianization H))) =
      (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : J →* Group.Abelianization J))).comp
        (Group.Abelianization.map f) := by
  dsimp only
  let : (H.map f).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, H.index_map_eq hf hker]
    exact Subgroup.FiniteIndex.index_ne_zero
  apply Group.Abelianization.hom_ext
  apply MonoidHom.ext
  intro p
  simp only [MonoidHom.comp_apply, Group.Abelianization.lift_apply_of,
    Group.Abelianization.map_of]
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def
    (Group.Abelianization.of : H →* Group.Abelianization H) T p]
  rw [MonoidHom.transfer_def
    (Group.Abelianization.of : H.map f →* Group.Abelianization (H.map f))
    (leftTransversalMapOfSurjective f hf H hker T) (f p)]
  rw [← leftTransversalMapOfSurjective_smul f hf H hker T p]
  exact leftTransversals_diff_natural_of_surjective
    f hf H hker T (p • T)

/-- Replacing a finite-index subgroup by an equal subgroup only transports
the codomain of transfer along the corresponding canonical equivalence. -/
theorem abelianization_transfer_congr_subgroup
    (H J : Subgroup P) (h : H = J)
    [H.FiniteIndex] [J.FiniteIndex] :
    (MulEquiv.subgroupCongr h).abelianizationCongr.toMonoidHom.comp
        (Group.Abelianization.lift
          (MonoidHom.transfer
            (Group.Abelianization.of : H →* Group.Abelianization H))) =
      Group.Abelianization.lift
        (MonoidHom.transfer
          (Group.Abelianization.of : J →* Group.Abelianization J)) := by
  subst J
  have hc : MulEquiv.subgroupCongr (show H = H from rfl) =
      MulEquiv.refl H := by
    ext x
    rfl
  rw [hc, abelianizationCongr_refl]
  exact MonoidHom.id_comp _

end
end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Degree.ProfiniteIntegerFiniteQuotient
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

namespace ClassFormation

open CategoryTheory CategoryTheory.Limits

/-!
# Finite quotient reductions of profinite integers

This module extends the concrete `ZHat` reduction maps to every finite-index
additive quotient of `ℤ`.  The construction first identifies such a subgroup
with the multiples of its index, then uses the existing reduction to `ZMod`
and Mathlib's `ZMod.lift`.
-/

noncomputable section

private theorem finiteIndexNormalAddSubgroup_eq_zmultiples_index
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    H.toAddSubgroup =
      AddSubgroup.zmultiples (H.toAddSubgroup.index : ℤ) := by
  obtain ⟨dH, hd⟩ := Int.subgroup_cyclic H.toAddSubgroup
  let d : ℤ := dH
  have hH : H.toAddSubgroup = AddSubgroup.zmultiples d := by
    ext z
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := hd ⟨z, hz⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    · rintro ⟨n, rfl⟩
      exact H.toAddSubgroup.zsmul_mem dH.property n
  have hindex : H.toAddSubgroup.index = d.natAbs := by
    rw [hH, Int.index_zmultiples]
  calc
    H.toAddSubgroup = AddSubgroup.zmultiples d := hH
    _ = AddSubgroup.zmultiples (d.natAbs : ℤ) :=
      (Int.zmultiples_natAbs d).symm
    _ = AddSubgroup.zmultiples (H.toAddSubgroup.index : ℤ) := by
      rw [hindex]

 theorem finiteIndexNormalAddSubgroup_index_pos
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    0 < H.toAddSubgroup.index :=
  Nat.pos_of_ne_zero H.isFiniteIndex'.index_ne_zero

 theorem finiteIndexNormalAddSubgroup_index_mem
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    (H.toAddSubgroup.index : ℤ) ∈ H.toAddSubgroup := by
  let n := H.toAddSubgroup.index
  change (n : ℤ) ∈ H.toAddSubgroup
  have hH : H.toAddSubgroup = AddSubgroup.zmultiples (n : ℤ) := by
    simpa only [n] using finiteIndexNormalAddSubgroup_eq_zmultiples_index H
  rw [hH, Int.mem_zmultiples_iff]

 noncomputable def zHatFiniteIndexQuotientReduction
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    ZMod H.toAddSubgroup.index →+ ℤ ⧸ H.toAddSubgroup :=
  ZMod.lift H.toAddSubgroup.index
    ⟨QuotientAddGroup.mk' H.toAddSubgroup, by
      change ((H.toAddSubgroup.index : ℤ) : ℤ ⧸ H.toAddSubgroup) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (finiteIndexNormalAddSubgroup_index_mem H)⟩

/-- The canonical reduction of `ZHat` to the finite quotient of `ℤ` by `H`. -/
noncomputable def zHatReductionToFiniteIndexQuotient
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    ZHat →ₜ+ ℤ ⧸ H.toAddSubgroup := by
  let quotientReduction :
      ZMod H.toAddSubgroup.index →ₜ+ ℤ ⧸ H.toAddSubgroup :=
    { toAddMonoidHom := zHatFiniteIndexQuotientReduction H
      continuous_toFun := continuous_of_discreteTopology }
  exact quotientReduction.comp
    (zHatReduction H.toAddSubgroup.index
      (finiteIndexNormalAddSubgroup_index_pos H))

/-- The finite quotient reduction extends the ordinary quotient map on integers. -/
@[simp]
theorem zHatReductionToFiniteIndexQuotient_intCast
    (H : FiniteIndexNormalAddSubgroup ℤ) (a : ℤ) :
    zHatReductionToFiniteIndexQuotient H (a : ZHat) =
      QuotientAddGroup.mk' H.toAddSubgroup a := by
  change zHatFiniteIndexQuotientReduction H
      (zHatReduction H.toAddSubgroup.index
        (finiteIndexNormalAddSubgroup_index_pos H) (a : ZHat)) =
    QuotientAddGroup.mk' H.toAddSubgroup a
  rw [zHatReduction_intCast]
  unfold zHatFiniteIndexQuotientReduction
  exact ZMod.lift_coe H.toAddSubgroup.index _ a

/-- The reduction to a finite-index quotient, regarded as a leg of the
finite-quotient diagram defining Mathlib's profinite completion of `ℤ`. -/
noncomputable def zHatFiniteIndexQuotientDiagramLeg
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    zHatProfiniteAddGrp ⟶
      (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ)).obj H := by
  change zHatProfiniteAddGrp ⟶
    ProfiniteAddGrp.ofFiniteAddGrp
      (FiniteAddGrp.of (ℤ ⧸ H.toAddSubgroup))
  let Q := FiniteAddGrp.of (ℤ ⧸ H.toAddSubgroup)
  letI : TopologicalSpace Q := ⊥
  letI : DiscreteTopology Q := discreteTopology_bot Q
  let quotientReduction : ZMod H.toAddSubgroup.index →ₜ+ Q :=
    { toAddMonoidHom := zHatFiniteIndexQuotientReduction H
      continuous_toFun := continuous_of_discreteTopology }
  let reduction : ZHat →ₜ+ Q :=
    quotientReduction.comp
      (zHatReduction H.toAddSubgroup.index
        (finiteIndexNormalAddSubgroup_index_pos H))
  exact ProfiniteAddGrp.ofHom reduction

/-- The diagram leg agrees with quotient reduction on the dense copy of
the integers in `ZHat`. -/
@[simp]
theorem zHatFiniteIndexQuotientDiagramLeg_intCast
    (H : FiniteIndexNormalAddSubgroup ℤ) (a : ℤ) :
    (zHatFiniteIndexQuotientDiagramLeg H).hom (a : ZHat) =
      QuotientAddGroup.mk' H.toAddSubgroup a := by
  change zHatReductionToFiniteIndexQuotient H (a : ZHat) =
    QuotientAddGroup.mk' H.toAddSubgroup a
  exact zHatReductionToFiniteIndexQuotient_intCast H a

/-- The finite-quotient reductions form a cone over the diagram of finite
index quotients of `ℤ`. -/
theorem zHatFiniteIndexQuotientDiagramLeg_naturality
    {H K : FiniteIndexNormalAddSubgroup ℤ} (f : H ⟶ K) :
    zHatFiniteIndexQuotientDiagramLeg H ≫
        (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ)).map f =
      zHatFiniteIndexQuotientDiagramLeg K := by
  let intCast : ℤ → zHatProfiniteAddGrp := fun a => (a : ZHat)
  have hdense : DenseRange intCast := by
    change DenseRange (Int.castRingHom ZHat)
    exact denseRange_intCast_zHat
  have hfun :
      ((zHatFiniteIndexQuotientDiagramLeg H ≫
          (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ)).map f).hom :
        zHatProfiniteAddGrp → _) =
        (zHatFiniteIndexQuotientDiagramLeg K).hom :=
    hdense.equalizer
      ((zHatFiniteIndexQuotientDiagramLeg H ≫
        (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ)).map f).hom.continuous_toFun)
      (zHatFiniteIndexQuotientDiagramLeg K).hom.continuous_toFun (by
        funext a
        change
          ((ProfiniteAddGrp.ProfiniteCompletion.diagram
            (AddGrpCat.of ℤ)).map f).hom
              ((zHatFiniteIndexQuotientDiagramLeg H).hom (a : ZHat)) =
            (zHatFiniteIndexQuotientDiagramLeg K).hom (a : ZHat)
        rw [zHatFiniteIndexQuotientDiagramLeg_intCast H a,
          zHatFiniteIndexQuotientDiagramLeg_intCast K a]
        rfl)
  exact ConcreteCategory.hom_ext _ _ fun x => congrFun hfun x

/-- The finite quotient reductions of `ZHat` are a cone over the finite-index
quotient diagram used by Mathlib to define the profinite completion of `ℤ`. -/
noncomputable def zHatFiniteIndexQuotientCone :
    Cone (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ)) where
  pt := zHatProfiniteAddGrp
  π :=
    { app := zHatFiniteIndexQuotientDiagramLeg
      naturality := by
        intro H K f
        change 𝟙 zHatProfiniteAddGrp ≫ zHatFiniteIndexQuotientDiagramLeg K =
          zHatFiniteIndexQuotientDiagramLeg H ≫
            (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ)).map f
        simpa only [Category.id_comp] using
          (zHatFiniteIndexQuotientDiagramLeg_naturality f).symm }

/-- The continuous additive map from `ZHat` to Mathlib's profinite completion
of the additive group of integers, induced by its finite quotient reductions. -/
noncomputable def zHatToIntegerProfiniteCompletion :
    zHatProfiniteAddGrp ⟶
      ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ) :=
  (ProfiniteAddGrp.limitConeIsLimit
    (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ))).lift
      zHatFiniteIndexQuotientCone

/-- Projecting the induced map to a finite quotient recovers its reduction map. -/
theorem zHatToIntegerProfiniteCompletion_fac
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    zHatToIntegerProfiniteCompletion ≫
        (ProfiniteAddGrp.limitCone
          (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ))).π.app H =
      zHatFiniteIndexQuotientDiagramLeg H := by
  exact (ProfiniteAddGrp.limitConeIsLimit
    (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ))).fac
      zHatFiniteIndexQuotientCone H

/-- On ordinary integers, the induced map is Mathlib's canonical completion map. -/
theorem zHatToIntegerProfiniteCompletion_intCast
    (a : ℤ) :
    zHatToIntegerProfiniteCompletion (a : ZHat) =
      ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ) a := by
  apply Subtype.ext
  funext H
  change
    ((ProfiniteAddGrp.limitCone
      (ProfiniteAddGrp.ProfiniteCompletion.diagram (AddGrpCat.of ℤ))).π.app H).hom
        (zHatToIntegerProfiniteCompletion (a : ZHat)) =
      QuotientAddGroup.mk' H.toAddSubgroup a
  rw [← zHatFiniteIndexQuotientDiagramLeg_intCast H a]
  exact ConcreteCategory.congr_hom
    (zHatToIntegerProfiniteCompletion_fac H) (a : ZHat)

private theorem zHatFiniteIndexQuotientReduction_injective
    (H : FiniteIndexNormalAddSubgroup ℤ) :
    Function.Injective (zHatFiniteIndexQuotientReduction H) := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  have hquotient :
      QuotientAddGroup.mk' H.toAddSubgroup a =
        QuotientAddGroup.mk' H.toAddSubgroup b := by
    simpa only [zHatFiniteIndexQuotientReduction, ZMod.lift_coe] using hxy
  have hmem : a - b ∈ H.toAddSubgroup :=
    (QuotientAddGroup.eq_iff_sub_mem).mp hquotient
  rw [finiteIndexNormalAddSubgroup_eq_zmultiples_index H,
    Int.mem_zmultiples_iff] at hmem
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  simpa only [neg_sub] using dvd_neg.mpr hmem

 theorem zHatToIntegerProfiniteCompletion_injective :
    Function.Injective
      (fun z : ZHat => zHatToIntegerProfiniteCompletion z) := by
  intro x y hxy
  apply ZHat.ext
  intro n hn
  have hnatAbs : (n : ℤ).natAbs = n := by
    cases n <;> rfl
  let H : FiniteIndexNormalAddSubgroup ℤ :=
    { toAddSubgroup := AddSubgroup.zmultiples (n : ℤ)
      isFiniteIndex' :=
        ⟨by
          simpa only [Int.index_zmultiples, hnatAbs] using
            Nat.ne_of_gt hn⟩ }
  have hindex : H.toAddSubgroup.index = n := by
    simp only [H, Int.index_zmultiples, hnatAbs]
  have hprojection := congrArg
    (fun z =>
      ((ProfiniteAddGrp.limitCone
        (ProfiniteAddGrp.ProfiniteCompletion.diagram
          (AddGrpCat.of ℤ))).π.app H).hom z)
    hxy
  have hleg :
      (zHatFiniteIndexQuotientDiagramLeg H).hom x =
        (zHatFiniteIndexQuotientDiagramLeg H).hom y := by
    calc
      (zHatFiniteIndexQuotientDiagramLeg H).hom x =
          ((ProfiniteAddGrp.limitCone
            (ProfiniteAddGrp.ProfiniteCompletion.diagram
              (AddGrpCat.of ℤ))).π.app H).hom
            (zHatToIntegerProfiniteCompletion x) :=
        (ConcreteCategory.congr_hom
          (zHatToIntegerProfiniteCompletion_fac H) x).symm
      _ = ((ProfiniteAddGrp.limitCone
            (ProfiniteAddGrp.ProfiniteCompletion.diagram
              (AddGrpCat.of ℤ))).π.app H).hom
            (zHatToIntegerProfiniteCompletion y) := hprojection
      _ = (zHatFiniteIndexQuotientDiagramLeg H).hom y :=
        ConcreteCategory.congr_hom
          (zHatToIntegerProfiniteCompletion_fac H) y
  have hreduction :
      zHatReduction H.toAddSubgroup.index
          (finiteIndexNormalAddSubgroup_index_pos H) x =
        zHatReduction H.toAddSubgroup.index
          (finiteIndexNormalAddSubgroup_index_pos H) y := by
    apply zHatFiniteIndexQuotientReduction_injective H
    change zHatReductionToFiniteIndexQuotient H x =
      zHatReductionToFiniteIndexQuotient H y
    exact hleg
  have hreductionAll :
      ∀ hm : 0 < H.toAddSubgroup.index,
        zHatReduction H.toAddSubgroup.index hm x =
          zHatReduction H.toAddSubgroup.index hm y := by
    intro hm
    exact hreduction
  have hreductionAtN :
      ∀ hm : 0 < n,
        zHatReduction n hm x = zHatReduction n hm y :=
    hindex ▸ hreductionAll
  exact hreductionAtN hn

 theorem zHatToIntegerProfiniteCompletion_surjective :
    Function.Surjective
      (fun z : ZHat => zHatToIntegerProfiniteCompletion z) := by
  have hsubset :
      Set.range
          (ProfiniteAddGrp.ProfiniteCompletion.etaFn
            (AddGrpCat.of ℤ)) ⊆
        Set.range (fun z : ZHat => zHatToIntegerProfiniteCompletion z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨(a : ZHat), zHatToIntegerProfiniteCompletion_intCast a⟩
  have hdense : DenseRange
      (fun z : ZHat => zHatToIntegerProfiniteCompletion z) :=
    (ProfiniteAddGrp.ProfiniteCompletion.denseRange
      (G := AddGrpCat.of ℤ)).mono hsubset
  have hclosed : IsClosed
      (Set.range (fun z : ZHat => zHatToIntegerProfiniteCompletion z)) :=
    zHatToIntegerProfiniteCompletion.hom.continuous_toFun.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr hclosed,
    Dense.closure_eq hdense]

/-- The canonical topological additive equivalence between `ZHat` and the
profinite completion of the additive group of integers. -/
noncomputable def zHatContinuousAddEquivIntegerProfiniteCompletion :
    ZHat ≃ₜ+
      ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ) := by
  have hcontinuous :
      Continuous (fun z : ZHat => zHatToIntegerProfiniteCompletion z) := by
    exact zHatToIntegerProfiniteCompletion.hom.continuous_toFun
  exact
    { (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun z : ZHat => zHatToIntegerProfiniteCompletion z)
        ⟨zHatToIntegerProfiniteCompletion_injective,
          zHatToIntegerProfiniteCompletion_surjective⟩)
      hcontinuous) with
      map_add' := zHatToIntegerProfiniteCompletion.hom.map_add }

/-- The forward map of the completion equivalence is the finite-quotient
comparison map. -/
@[simp]
theorem zHatContinuousAddEquivIntegerProfiniteCompletion_apply (z : ZHat) :
    zHatContinuousAddEquivIntegerProfiniteCompletion z =
      zHatToIntegerProfiniteCompletion z :=
  rfl

/-- The canonical continuous additive map from the profinite completion of
the integers back to `ZHat`. -/
noncomputable def integerProfiniteCompletionToZHat :
    ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ) ⟶
      zHatProfiniteAddGrp :=
  ProfiniteAddGrp.ofHom
    (zHatContinuousAddEquivIntegerProfiniteCompletion.symm :
      ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ) →ₜ+ ZHat)

/-- The map from the profinite completion to `ZHat` extends the ordinary
integer embedding. -/
@[simp]
theorem integerProfiniteCompletionToZHat_etaFn (a : ℤ) :
    integerProfiniteCompletionToZHat
        (ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ) a) =
      (a : ZHat) := by
  change zHatContinuousAddEquivIntegerProfiniteCompletion.symm
      (ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ) a) =
    (a : ZHat)
  apply zHatContinuousAddEquivIntegerProfiniteCompletion.injective
  rw [zHatContinuousAddEquivIntegerProfiniteCompletion.apply_symm_apply]
  simpa only [zHatContinuousAddEquivIntegerProfiniteCompletion_apply] using
    (zHatToIntegerProfiniteCompletion_intCast a).symm

/-- The inverse map of the completion equivalence is the canonical comparison
map back to `ZHat`. -/
@[simp]
theorem zHatContinuousAddEquivIntegerProfiniteCompletion_symm_apply
    (x : ProfiniteAddGrp.ProfiniteCompletion.completion
      (AddGrpCat.of ℤ)) :
    zHatContinuousAddEquivIntegerProfiniteCompletion.symm x =
      integerProfiniteCompletionToZHat x :=
  rfl

end

end ClassFormation

end
