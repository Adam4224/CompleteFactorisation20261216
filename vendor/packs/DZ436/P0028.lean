-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import DZ436.P0008
public import DZ436.P0024
public import DZ436.P0005
public import DZ436.P0011
public import DZ436.P0001

@[expose] public section

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.FrobeniusActionRemainder
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Frobenius action remainders

This file develops the Frobenius exponent, conjugation, quotient-action, and
action-remainder identities used by reciprocity-map multiplicativity.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

section frobeniusAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The exponent is additive under multiplication in the Frobenius
semigroup. -/
@[simp]
theorem frobeniusExponent_mul (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ₁ σ₂ : D.FrobeniusElements K L hLK) :
    D.frobeniusExponent K L hLK (σ₁ * σ₂) =
      D.frobeniusExponent K L hLK σ₁ +
      D.frobeniusExponent K L hLK σ₂ := by
  apply proCIntegerOne_pow_nat_injective
  calc
    (Multiplicative.ofAdd (1 : ZHat)) ^
        D.frobeniusExponent K L hLK (σ₁ * σ₂) =
      D.extensionNormalizedDegree K L hLK (σ₁ * σ₂).1 :=
        (D.extensionNormalizedDegree_frobenius_eq_pow K L hLK
          (σ₁ * σ₂)).symm
    _ = D.extensionNormalizedDegree K L hLK σ₁.1 *
        D.extensionNormalizedDegree K L hLK σ₂.1 := by
      rw [frobeniusMul_coe, map_mul]
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^
            D.frobeniusExponent K L hLK σ₁ *
        (Multiplicative.ofAdd (1 : ZHat)) ^
            D.frobeniusExponent K L hLK σ₂ := by
      rw [D.extensionNormalizedDegree_frobenius_eq_pow,
        D.extensionNormalizedDegree_frobenius_eq_pow]
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^
            (D.frobeniusExponent K L hLK σ₁ +
              D.frobeniusExponent K L hLK σ₂) := by
      rw [pow_add]

end DegreeData

end frobeniusAlgebra

section frobeniusQuotientActions

/-!
Mathlib's `Rep ℤ G` requires its coefficient ring and acting group in the
same universe, so this representation-bearing portion has `G : IntegralRepGroupType`.
-/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- A Frobenius element fixes the elements of its actual fixed field,
viewed inside `A_{\widetilde L}`. -/
theorem frobeniusQuotientAction_fixedFieldInclusion (D : DegreeData G)
    (A : Rep ℤ G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (σ : D.FrobeniusElements K L hLK)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    D.frobeniusQuotientAction A K.field L hLK σ.1
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) =
      fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
        (D.maximalUnramifiedField L)
        (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a := by
  let k : K.field.toSubgroup := Quotient.out σ.1
  have hσk : σ.1 = QuotientGroup.mk k := (Quotient.out_eq' σ.1).symm
  have hσClosure : σ.1 ∈
      (D.frobeniusClosure K L hLK σ).toSubgroup := by
    exact Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure (by simp))
  have hkFixed : k ∈ D.frobeniusFixedSubgroupWithin K L hLK σ := by
    change QuotientGroup.mk k ∈
      (D.frobeniusClosure K L hLK σ).toSubgroup
    rw [← hσk]
    exact hσClosure
  rw [← D.extensionSubgroup_frobeniusFixedField K L hLK σ] at hkFixed
  obtain ⟨s, hs⟩ := hkFixed
  rw [hσk]
  apply Subtype.ext
  change A.ρ k.1 a.1 = a.1
  let sFixed : (D.frobeniusFixedField K L hLK σ).toSubgroup :=
    ⟨s.1, ⟨s, hs.1, rfl⟩⟩
  have hsval : sFixed.1 = k.1 := hs.2
  rw [← hsval]
  exact a.2 sFixed

end DegreeData

end frobeniusQuotientActions

section actionRemainderAlgebra

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- For the left `Rep` action, the remainder corresponding to the
right-action notation is `φⁿσ⁻¹`. -/
def frobeniusActionRemainder (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) :
    K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK :=
  φ.1 ^ D.frobeniusExponent K L hLK σ * σ.1⁻¹

/-- If `φ` has Frobenius exponent one, its action remainder has normalized
degree zero. -/
theorem frobeniusActionRemainder_mem_degreeKernel (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK)
    (hφ : D.frobeniusExponent K L hLK φ = 1) :
    D.frobeniusActionRemainder K L hLK φ σ ∈
      (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker := by
  change D.extensionNormalizedDegree K L hLK
      (φ.1 ^ D.frobeniusExponent K L hLK σ * σ.1⁻¹) = 1
  rw [map_mul, map_pow, map_inv,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK φ, hφ]
  simp

/-- Conjugate adapted to the left action:
`σ₄ˡ = φⁿ²σ₁φ⁻ⁿ²`. -/
def frobeniusActionConjugate (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    D.FrobeniusElements K L hLK := by
  let n := D.frobeniusExponent K L hLK σ
  refine ⟨φ.1 ^ m * σ.1 * φ.1⁻¹ ^ m, n,
    D.frobeniusExponent_pos K L hLK σ, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_inv,
    D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ]
  simp [n, mul_assoc]

/-- The underlying quotient element of the Frobenius action conjugate. -/
@[simp]
theorem frobeniusActionConjugate_coe (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    (D.frobeniusActionConjugate K L hLK φ σ m).1 =
      φ.1 ^ m * σ.1 * φ.1⁻¹ ^ m := by
  simp [frobeniusActionConjugate]

/-- Frobenius action conjugation preserves the Frobenius exponent. -/
@[simp]
theorem frobeniusExponent_actionConjugate (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    D.frobeniusExponent K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ m) =
      D.frobeniusExponent K L hLK σ := by
  apply proCIntegerOne_pow_nat_injective
  calc
    (Multiplicative.ofAdd (1 : ZHat)) ^
        D.frobeniusExponent K L hLK
          (D.frobeniusActionConjugate K L hLK φ σ m) =
      D.extensionNormalizedDegree K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ m).1 :=
          (D.extensionNormalizedDegree_frobenius_eq_pow K L hLK
            (D.frobeniusActionConjugate K L hLK φ σ m)).symm
    _ = (Multiplicative.ofAdd (1 : ZHat)) ^
          D.frobeniusExponent K L hLK σ := by
      rw [frobeniusActionConjugate_coe, map_mul, map_mul, map_pow, map_pow,
        map_inv,
        D.extensionNormalizedDegree_frobenius_eq_pow K L hLK σ]
      simp [mul_assoc]

/-- The fixed field of the left-action conjugate
`φᵐσφ⁻ᵐ` is the corresponding conjugate of the fixed field of
`σ`.  The representative is only used to express the quotient
conjugation in the ambient absolute Galois group. -/
theorem conjugate_frobeniusFixedField_actionConjugate
    (D : DegreeData G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK) (m : ℕ) :
    let q := φ.1 ^ m
    let k : K.field.toSubgroup := Quotient.out q
    conjugateClosedSubgroup
        (D.frobeniusFixedField K L hLK σ) k.1⁻¹ =
      D.frobeniusFixedField K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ m) := by
  dsimp only
  let q := φ.1 ^ m
  let k : K.field.toSubgroup := Quotient.out q
  let σ' := D.frobeniusActionConjugate K L hLK φ σ m
  have hkq :
      (QuotientGroup.mk k :
        K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) = q :=
    Quotient.out_eq' q
  have hσ' : σ'.1 = q * σ.1 * q⁻¹ := by
    simp [σ', q, frobeniusActionConjugate_coe]
  ext x
  change x ∈ conjugateClosedSubgroup
      (D.frobeniusFixedField K L hLK σ) k.1⁻¹ ↔
    x ∈ D.frobeniusFixedField K L hLK σ'
  rw [conjugateClosedSubgroup_mem]
  constructor
  · intro hx
    obtain ⟨t, htClosure, htx⟩ := hx
    let xK : K.field.toSubgroup := ⟨x, by
      have htK : t.1 ∈ K.field.toSubgroup := t.2
      have htxval : t.1 = k.1⁻¹ * x * k.1 := by simpa using htx
      have hxval : x = k.1 * t.1 * k.1⁻¹ := by
        calc
          x = k.1 * (k.1⁻¹ * x * k.1) * k.1⁻¹ := by
            simp [mul_assoc]
          _ = k.1 * t.1 * k.1⁻¹ := by rw [htxval]
      rw [hxval]
      exact K.field.toSubgroup.mul_mem
        (K.field.toSubgroup.mul_mem k.2 htK) (K.field.toSubgroup.inv_mem k.2)⟩
    have htClosure' : QuotientGroup.mk t ∈
        (closedSubgroupGenerated ({σ.1} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      simpa [DegreeData.frobeniusClosure] using htClosure
    have hxClosure' : q * QuotientGroup.mk t * q⁻¹ ∈
        (closedSubgroupGenerated ({σ'.1} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      rw [hσ']
      exact (mem_closedSubgroupGenerated_conjugate_iff
        q σ.1 (QuotientGroup.mk t)).mp htClosure'
    have hxClosure : QuotientGroup.mk xK ∈
        (D.frobeniusClosure K L hLK σ').toSubgroup := by
      have hxK : xK = k * t * k⁻¹ := by
        apply Subtype.ext
        dsimp [xK]
        have htxval : t.1 = k.1⁻¹ * x * k.1 := by simpa using htx
        calc
          x = k.1 * (k.1⁻¹ * x * k.1) * k.1⁻¹ := by
            simp [mul_assoc]
          _ = k.1 * t.1 * k.1⁻¹ := by rw [htxval]
      rw [hxK]
      change (QuotientGroup.mk k :
          K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) *
          QuotientGroup.mk t * (QuotientGroup.mk k)⁻¹ ∈ _
      rw [hkq]
      simpa [DegreeData.frobeniusClosure] using hxClosure'
    exact ⟨xK, hxClosure, rfl⟩
  · intro hx
    obtain ⟨t, htClosure, htx⟩ := hx
    let yK : K.field.toSubgroup := ⟨k.1⁻¹ * x * k.1, by
      have htK : t.1 ∈ K.field.toSubgroup := t.2
      rw [← htx]
      exact K.field.toSubgroup.mul_mem
        (K.field.toSubgroup.mul_mem (K.field.toSubgroup.inv_mem k.2) htK) k.2⟩
    have htClosure' : QuotientGroup.mk t ∈
        (closedSubgroupGenerated ({σ'.1} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      simpa [DegreeData.frobeniusClosure] using htClosure
    have hyClosure' : QuotientGroup.mk yK ∈
        (closedSubgroupGenerated ({σ.1} : Set
          (K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK))).toSubgroup := by
      apply (mem_closedSubgroupGenerated_conjugate_iff
        q σ.1 (QuotientGroup.mk yK)).mpr
      have hyK : k * yK * k⁻¹ = t := by
        apply Subtype.ext
        dsimp [yK]
        simpa [mul_assoc] using htx.symm
      have hyKq : q * QuotientGroup.mk yK * q⁻¹ =
          (QuotientGroup.mk t :
            K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) := by
        rw [← hkq]
        simpa using congrArg
          (fun z : K.field.toSubgroup =>
            (QuotientGroup.mk z :
              K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK)) hyK
      rw [hyKq]
      rw [← hσ']
      exact htClosure'
    exact ⟨yK, by simpa [DegreeData.frobeniusClosure] using hyClosure', by simp [yK]⟩

end DegreeData

end actionRemainderAlgebra

section actionRemainderMultiplication

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- Left-action translation of `τ₃=τ₂τ₄`: conjugation moves to
the second factor and the order reverses. -/
theorem frobeniusActionRemainder_mul (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ₁ σ₂ : D.FrobeniusElements K L hLK) :
    D.frobeniusActionRemainder K L hLK φ (σ₁ * σ₂) =
      D.frobeniusActionRemainder K L hLK φ
          (D.frobeniusActionConjugate K L hLK φ σ₂
            (D.frobeniusExponent K L hLK σ₁)) *
        D.frobeniusActionRemainder K L hLK φ σ₁ := by
  simp [frobeniusActionRemainder, frobeniusExponent_mul,
    frobeniusActionConjugate_coe, frobeniusExponent_actionConjugate,
    frobeniusMul_coe, pow_add, mul_assoc]
  have hp : φ.1 ^ D.frobeniusExponent K L hLK σ₁ *
      φ.1 ^ D.frobeniusExponent K L hLK σ₂ =
      φ.1 ^ D.frobeniusExponent K L hLK σ₂ *
        φ.1 ^ D.frobeniusExponent K L hLK σ₁ := by
    rw [← pow_add, ← pow_add, Nat.add_comm]
  calc
    φ.1 ^ D.frobeniusExponent K L hLK σ₁ *
          (φ.1 ^ D.frobeniusExponent K L hLK σ₂ *
            (σ₂.1⁻¹ * σ₁.1⁻¹)) =
        (φ.1 ^ D.frobeniusExponent K L hLK σ₁ *
          φ.1 ^ D.frobeniusExponent K L hLK σ₂) *
            (σ₂.1⁻¹ * σ₁.1⁻¹) := by rw [mul_assoc]
    _ = (φ.1 ^ D.frobeniusExponent K L hLK σ₂ *
          φ.1 ^ D.frobeniusExponent K L hLK σ₁) *
            (σ₂.1⁻¹ * σ₁.1⁻¹) := by rw [hp]
    _ = φ.1 ^ D.frobeniusExponent K L hLK σ₂ *
          (φ.1 ^ D.frobeniusExponent K L hLK σ₁ *
            (σ₂.1⁻¹ * σ₁.1⁻¹)) := by rw [mul_assoc]

end DegreeData

end actionRemainderMultiplication

section fixedFieldRemainderActions

/-!
Mathlib's `Rep ℤ G` requires its coefficient ring and acting group in the
same universe, so this representation-bearing portion has `G : IntegralRepGroupType`.
-/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- On the fixed field of `σ`, the left-action remainder acts exactly as
the `n`-th power of `φ`. -/
theorem frobeniusActionRemainder_apply_fixedField (D : DegreeData G)
    (A : Rep ℤ G) [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ : D.FrobeniusElements K L hLK)
    (a : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ)) :
    D.frobeniusQuotientAction A K.field L hLK
        (D.frobeniusActionRemainder K L hLK φ σ)
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) =
      D.frobeniusQuotientAction A K.field L hLK
        (φ.1 ^ D.frobeniusExponent K L hLK σ)
        (fixedFieldInclusion A (D.frobeniusFixedField K L hLK σ)
          (D.maximalUnramifiedField L)
          (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a) := by
  let aI := fixedFieldInclusion A
    (D.frobeniusFixedField K L hLK σ)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ) a
  let B := D.frobeniusQuotientRepresentation A K.field L hLK
  have hfix : B.ρ σ.1 aI = aI := by
    change D.frobeniusQuotientAction A K.field L hLK σ.1 aI = aI
    exact D.frobeniusQuotientAction_fixedFieldInclusion A K L hLK σ a
  have hinv : B.ρ σ.1⁻¹ aI = aI := by
    have hmul : B.ρ (σ.1⁻¹ * σ.1) aI = aI := by
      rw [inv_mul_cancel, map_one]
      rfl
    rw [map_mul] at hmul
    change B.ρ σ.1⁻¹ (B.ρ σ.1 aI) = aI at hmul
    rw [hfix] at hmul
    exact hmul
  change B.ρ
      (φ.1 ^ D.frobeniusExponent K L hLK σ * σ.1⁻¹) aI =
    B.ρ (φ.1 ^ D.frobeniusExponent K L hLK σ) aI
  rw [map_mul]
  change B.ρ (φ.1 ^ D.frobeniusExponent K L hLK σ) (B.ρ σ.1⁻¹ aI) =
    B.ρ (φ.1 ^ D.frobeniusExponent K L hLK σ) aI
  rw [hinv]

end DegreeData

end fixedFieldRemainderActions

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.PrimeUnitDifferences
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite-stage unit differences of Frobenius primes

This file proves that differences of Frobenius fixed-field primes, including
differences from quotient-action translates, come from finite-stage units.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- Two prime elements coming from Frobenius fixed fields differ by a
finite-stage unit after inclusion in `A_{\widetilde L}`. The common stage is
their finite compositum, which is unramified over both fixed fields. -/
theorem frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ τ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK)
    (πσ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ))
    (πτ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK τ))
    (hπσ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ,
          D.frobeniusFixedField_absoluteFinite K L hLK σ⟩
      v.IsPrimeElement Sigma πσ)
    (hπτ :
      let KR := K.toFiniteResidueAbstractField D
      let Tau : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK τ,
          D.frobeniusFixedField_absoluteFinite K L hLK τ⟩
      v.IsPrimeElement Tau πτ) :
    let KR := K.toFiniteResidueAbstractField D
    let E := D.maximalUnramifiedField L
    let pσ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ) E
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ) πσ
    let pτ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK τ) E
      (D.fieldInertia_le_frobeniusFixedField KR L hLK τ) πτ
    pσ - pτ ∈ v.infiniteUnitAddSubgroup E K
      (D.maximalUnramifiedField_le_of_le hLK) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let E := D.maximalUnramifiedField L
  let S := D.frobeniusFixedField KR L hLK σ
  let T := D.frobeniusFixedField KR L hLK τ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le KR L hLK σ
  let hTK : T.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le KR L hLK τ
  let M := D.frobeniusFixedIntermediateField KR L hLK σ
  let N := D.frobeniusFixedIntermediateField KR L hLK τ
  let P := M.compositum N
  let hPS : P.field.toSubgroup ≤ S.toSubgroup :=
    M.compositum_le_left N
  let hPT : P.field.toSubgroup ≤ T.toSubgroup :=
    M.compositum_le_right N
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let hTabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) T (le_baseField T)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK τ
  let Sigma : FiniteAbstractField G := ⟨S, hSabsolute⟩
  let Tau : FiniteAbstractField G := ⟨T, hTabsolute⟩
  let hPfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) := P.finite
  let Pi : FiniteAbstractField G := P.toFiniteAbstractField K
  let hPSfinite : Finite
      (S.toSubgroup ⧸ extensionSubgroup S P.field hPS) :=
    FiniteIntermediateField.finite_extension_of_le P.below hSK hPS
  let hPTfinite : Finite
      (T.toSubgroup ⧸ extensionSubgroup T P.field hPT) :=
    FiniteIntermediateField.finite_extension_of_le P.below hTK hPT
  let EPS : FiniteAbstractFieldExtension G :=
    { field := Pi
      base := Sigma
      below := hPS
      finiteQuotient := hPSfinite }
  let EPT : FiniteAbstractFieldExtension G :=
    { field := Pi
      base := Tau
      below := hPT
      finiteQuotient := hPTfinite }
  have hPSunramified :
      EPS.IsUnramified D := by
    change D.fieldInertia S ≤ P.field.toSubgroup
    have hSI : D.fieldInertia S = D.fieldInertia L := by
      simpa [S] using
        D.frobeniusFixedField_fieldInertia KR L hLK σ
    rw [hSI]
    exact P.above
  have hPTunramified :
      EPT.IsUnramified D := by
    change D.fieldInertia T ≤ P.field.toSubgroup
    have hTI : D.fieldInertia T = D.fieldInertia L := by
      simpa [T] using
        D.frobeniusFixedField_fieldInertia KR L hLK τ
    rw [hTI]
    exact P.above
  let πσP := fixedFieldInclusion A S P.field hPS πσ
  let πτP := fixedFieldInclusion A T P.field hPT πτ
  have hπσP : v.IsPrimeElement Pi πσP := by
    exact v.prime_of_unramified EPS hPSunramified πσ hπσ
  have hπτP : v.IsPrimeElement Pi πτP := by
    exact v.prime_of_unramified EPT hPTunramified πτ hπτ
  let uP : v.unitAddSubgroup Pi :=
    ⟨πσP - πτP,
      v.sub_mem_unitAddSubgroup_of_prime Pi hπτP hπσP⟩
  rw [v.mem_infiniteUnitAddSubgroup_iff]
  refine ⟨P, uP, ?_⟩
  apply Subtype.ext
  rfl

/-- The difference between a prime and any `G(\widetilde L/K)`-translate
of it is a finite-stage unit.  A finite Galois refinement of the prime's
fixed field supplies a stage stable under the chosen quotient
representative. -/
theorem frobeniusPrime_actionDifference_mem_infiniteUnitAddSubgroup
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ : D.FrobeniusElements (K.toFiniteResidueAbstractField D) L hLK)
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ))
    (hπ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ,
          D.frobeniusFixedField_absoluteFinite K L hLK σ⟩
      v.IsPrimeElement Sigma π)
    (q : K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) :
    let KR := K.toFiniteResidueAbstractField D
    let E := D.maximalUnramifiedField L
    let p := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ) E
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ) π
    p - D.frobeniusQuotientAction A K.field L hLK q p ∈
      v.infiniteUnitAddSubgroup E K
        (D.maximalUnramifiedField_le_of_le hLK) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let E := D.maximalUnramifiedField L
  let S := D.frobeniusFixedField KR L hLK σ
  let hSK : S.toSubgroup ≤ K.field.toSubgroup :=
    D.frobeniusFixedField_le KR L hLK σ
  let M := D.frobeniusFixedIntermediateField KR L hLK σ
  let hEnormal : (extensionSubgroup K.field E
      (D.maximalUnramifiedField_le_of_le hLK)).Normal :=
    D.extensionSubgroup_maximalUnramifiedField_normal K.field L hLK
  let P := M.galoisRefinement
  let hPS : P.field.toSubgroup ≤ S.toSubgroup :=
    M.galoisRefinement_le_field
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let Sigma : FiniteAbstractField G := ⟨S, hSabsolute⟩
  let hPfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field P.field P.below) := P.finite
  let Pi : FiniteAbstractField G := P.toFiniteAbstractField K
  let hPSfinite : Finite
      (S.toSubgroup ⧸ extensionSubgroup S P.field hPS) :=
    FiniteIntermediateField.finite_extension_of_le P.below hSK hPS
  let hPnormal : (extensionSubgroup K.field P.field P.below).Normal := by
    exact FiniteIntermediateField.galoisRefinement_normal M
  let EPS : FiniteAbstractFieldExtension G :=
    { field := Pi
      base := Sigma
      below := hPS
      finiteQuotient := hPSfinite }
  let EPK : FiniteAbstractFieldExtension G :=
    { field := Pi
      base := K
      below := P.below
      finiteQuotient := hPfinite }
  have hPSunramified :
      EPS.IsUnramified D := by
    change D.fieldInertia S ≤ P.field.toSubgroup
    have hSI : D.fieldInertia S = D.fieldInertia L := by
      simpa [S] using
        D.frobeniusFixedField_fieldInertia KR L hLK σ
    rw [hSI]
    exact P.above
  let πP := fixedFieldInclusion A S P.field hPS π
  have hπP : v.IsPrimeElement Pi πP := by
    exact v.prime_of_unramified EPS hPSunramified π hπ
  let k : K.field.toSubgroup := Quotient.out q
  let πqP := normalExtensionAction A K.field P.field P.below hPnormal k πP
  have hπqP : v.IsPrimeElement Pi πqP := by
    change v.valuationAt Pi πP = v.oneValue at hπP
    change v.valuationAt Pi πqP = v.oneValue
    calc
      v.valuationAt Pi πqP = v.valuationAt Pi πP := by
        have hvaluation :=
          v.valuationAt_normalExtensionAction EPK hPnormal k πP
        change v.valuationAt Pi
            (normalExtensionAction A K.field P.field P.below hPnormal k πP) =
          v.valuationAt Pi πP at hvaluation
        exact hvaluation
      _ = v.oneValue := hπP
  let uP : v.unitAddSubgroup Pi :=
    ⟨πP - πqP,
      v.sub_mem_unitAddSubgroup_of_prime Pi hπqP hπP⟩
  rw [v.mem_infiniteUnitAddSubgroup_iff]
  refine ⟨P, uP, ?_⟩
  have hkq : (QuotientGroup.mk k :
      K.field.toSubgroup ⧸ D.extensionInertiaWithin K.field L hLK) = q :=
    Quotient.out_eq' q
  rw [← hkq, D.frobeniusQuotientAction_mk]
  apply Subtype.ext
  rfl

end DegreeData

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.ConjugatePrimeNorm
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norms of primes in conjugate Frobenius fixed fields

This file transports prime elements across Frobenius-action conjugation and
proves equality of their relative norms in the base fixed field.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

section conjugatePrimeNorms

/-!
Mathlib's `Rep ℤ G` requires its coefficient ring and acting group in the
same universe, so this representation-bearing portion has `G : IntegralRepGroupType`.
-/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The prime used for the conjugate Frobenius fixed field may be chosen
as the conjugate of a prime in the original fixed field.  Conjugation compatibility of normalized valuations preserves primality, while conjugation equivariance of the relative
norm and the fact that the conjugating representative lies in `G_K` give
equality of the two norms in `A_K`. -/
theorem exists_primeElement_frobeniusActionConjugate_norm_eq
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ σ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK) (m : ℕ)
    (π : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ))
    (hπ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ,
          D.frobeniusFixedField_absoluteFinite K L hLK σ⟩
      v.IsPrimeElement Sigma π) :
    let KR := K.toFiniteResidueAbstractField D
    let σ' := D.frobeniusActionConjugate KR L hLK φ σ m
    let S := D.frobeniusFixedField KR L hLK σ
    let S' := D.frobeniusFixedField KR L hLK σ'
    let hSK := D.frobeniusFixedField_le KR L hLK σ
    let hS'K := D.frobeniusFixedField_le KR L hLK σ'
    letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
      D.frobeniusFixedField_finite KR L hLK σ
    letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S' hS'K) :=
      D.frobeniusFixedField_finite KR L hLK σ'
    let Sigma' : FiniteAbstractField G :=
      ⟨S', D.frobeniusFixedField_absoluteFinite K L hLK σ'⟩
    ∃ π' : ambientFixedAddSubgroup A S',
      v.IsPrimeElement Sigma' π' ∧
        relativeNorm A K.field S' hS'K π' =
          relativeNorm A K.field S hSK π := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let σ' := D.frobeniusActionConjugate KR L hLK φ σ m
  let S := D.frobeniusFixedField KR L hLK σ
  let S' := D.frobeniusFixedField KR L hLK σ'
  let hSK := D.frobeniusFixedField_le KR L hLK σ
  let hS'K := D.frobeniusFixedField_le KR L hLK σ'
  let hSfinite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S hSK) :=
    D.frobeniusFixedField_finite KR L hLK σ
  let hS'finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S' hS'K) :=
    D.frobeniusFixedField_finite KR L hLK σ'
  let hSabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S (le_baseField S)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ
  let hS'absolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S' (le_baseField S')) :=
    D.frobeniusFixedField_absoluteFinite K L hLK σ'
  let Sigma : FiniteAbstractField G := ⟨S, hSabsolute⟩
  let Sigma' : FiniteAbstractField G := ⟨S', hS'absolute⟩
  let q := φ.1 ^ m
  let k : K.field.toSubgroup := Quotient.out q
  let s : G := k.1⁻¹
  let C := conjugateClosedSubgroup S s
  let Kc := conjugateClosedSubgroup K.field s
  let hCS := conjugateClosedSubgroup_mono hSK s
  have hC : C = S' := by
    simpa [C, S, S', σ', q, k, s] using
      D.conjugate_frobeniusFixedField_actionConjugate KR L hLK φ σ m
  have hKc : Kc = K.field := by
    ext x
    change x ∈ conjugateClosedSubgroup K.field s ↔ x ∈ K.field
    rw [conjugateClosedSubgroup_mem]
    constructor
    · intro hx
      change x ∈ K.field.toSubgroup
      simpa [s, mul_assoc] using K.field.toSubgroup.mul_mem
        (K.field.toSubgroup.mul_mem k.2 hx) (K.field.toSubgroup.inv_mem k.2)
    · intro hx
      change s * x * s⁻¹ ∈ K.field.toSubgroup
      simpa [s] using K.field.toSubgroup.mul_mem
        (K.field.toSubgroup.mul_mem (K.field.toSubgroup.inv_mem k.2) hx) k.2
  let hCabsolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) C (le_baseField C)) :=
    Finite.of_equiv
      ((baseField G).toSubgroup ⧸
        extensionSubgroup (baseField G) S (le_baseField S))
      (by
        simpa [C, baseField] using
          (absoluteConjugateCosetEquiv S s).symm)
  let SigmaC : FiniteAbstractField G := Sigma.conjugate s
  let πC : ambientFixedAddSubgroup A C :=
    conjugateFixedElement A S s π
  let π' : ambientFixedAddSubgroup A S' :=
    ⟨πC.1, by rw [← hC]; exact πC.2⟩
  have hπC : v.IsPrimeElement SigmaC πC := by
    change v.valuationAt Sigma π = v.oneValue at hπ
    change v.valuationAt SigmaC πC = v.oneValue
    have hconj : v.valuationAt SigmaC πC = v.valuationAt Sigma π := by
      simpa [C, SigmaC, Sigma, πC] using
        v.normalizedValuation_conjugate Sigma s π
    exact hconj.trans hπ
  have hπ' : v.IsPrimeElement Sigma' π' := by
    change v.valuationAt SigmaC πC = v.oneValue at hπC
    change v.valuationAt Sigma' π' = v.oneValue
    have valuation_transport
        (C₀ S₀ : FiniteAbstractField G)
        (h : C₀.field = S₀.field)
        (aC : ambientFixedAddSubgroup A C₀.field)
        (aS : ambientFixedAddSubgroup A S₀.field)
        (ha : aC.1 = aS.1) :
        v.valuationAt S₀ aS = v.valuationAt C₀ aC := by
      cases C₀ with
      | mk C₀ hC₀ =>
          cases S₀ with
          | mk S₀ hS₀ =>
              dsimp only at h
              subst S₀
              congr 1
              exact Subtype.ext ha.symm
    have hSigmaField : SigmaC.field = Sigma'.field := by
      change C = S'
      exact hC
    have hv : v.valuationAt Sigma' π' = v.valuationAt SigmaC πC :=
      valuation_transport SigmaC Sigma' hSigmaField πC π' rfl
    exact hv.trans hπC
  refine ⟨π', hπ', ?_⟩
  let hCSfinite : Finite
      (Kc.toSubgroup ⧸ extensionSubgroup Kc C hCS) :=
    finite_conjugateExtension K.field S hSK s
  have hnormC := relativeNorm_conjugate_apply A K.field S hSK s π
  apply Subtype.ext
  have relativeNorm_transport
      (K₀ K₁ L₀ L₁ : ClosedSubgroup G)
      (h₀ : L₀.toSubgroup ≤ K₀.toSubgroup)
      (h₁ : L₁.toSubgroup ≤ K₁.toSubgroup)
      [Finite (K₀.toSubgroup ⧸ extensionSubgroup K₀ L₀ h₀)]
      [Finite (K₁.toSubgroup ⧸ extensionSubgroup K₁ L₁ h₁)]
      (hK₀ : K₀ = K₁) (hL₀ : L₀ = L₁)
      (a₀ : ambientFixedAddSubgroup A L₀)
      (a₁ : ambientFixedAddSubgroup A L₁)
      (ha : a₀.1 = a₁.1) :
      ((relativeNorm A K₀ L₀ h₀ a₀ :
        ambientFixedAddSubgroup A K₀) : A.V) =
      ((relativeNorm A K₁ L₁ h₁ a₁ :
        ambientFixedAddSubgroup A K₁) : A.V) := by
    subst K₁
    subst L₁
    have ha' : a₀ = a₁ := Subtype.ext ha
    subst a₁
    rfl
  have hleft :
      ((relativeNorm A K.field S' hS'K π' :
        ambientFixedAddSubgroup A K.field) : A.V) =
      ((relativeNorm A Kc C hCS πC :
        ambientFixedAddSubgroup A Kc) : A.V) := by
    exact (relativeNorm_transport Kc K.field C S' hCS hS'K
      hKc hC πC π' rfl).symm
  calc
    ((relativeNorm A K.field S' hS'K π' :
        ambientFixedAddSubgroup A K.field) : A.V) =
        ((relativeNorm A Kc C hCS πC :
          ambientFixedAddSubgroup A Kc) : A.V) := hleft
    _ = ((conjugateFixedElement A K.field s
        (relativeNorm A K.field S hSK π) :
          ambientFixedAddSubgroup A Kc) : A.V) :=
      congrArg Subtype.val hnormC
    _ = ((relativeNorm A K.field S hSK π :
        ambientFixedAddSubgroup A K.field) : A.V) := by
      rw [conjugateFixedElement_coe]
      have hs : s⁻¹ = k.1 := by simp [s]
      rw [hs]
      change A.ρ k.1 (relativeNorm A K.field S hSK π).1 =
        (relativeNorm A K.field S hSK π).1
      exact (relativeNorm A K.field S hSK π).2 k

end DegreeData

end conjugatePrimeNorms

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.CorrectionSum
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Correction sums for reciprocity multiplicativity

This file packages the three correction coefficients and action elements,
proves their degree-zero property, and identifies their action-difference sum.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory
open scoped BigOperators

/-- Correction coefficients in the order produced by the left-action
translation of the Frobenius multiplicativity identity. -/
def frobeniusMultiplicativityCorrectionTerm
    {R : IntegralRepGroupType} [Group R]
    (B : Rep ℤ R) (τ₁ : R) (p₁ p₃ p₄ : B.V) : Fin 3 → B.V :=
  ![p₄ - p₃, p₁ - p₃, p₃ - B.ρ τ₁ p₃]

/-- The corresponding left-action elements are `τ₄,τ₁,τ₄`.
The last action is `τ₄` because the product in the actual `(*)`
identity is `τ₄τ₁`. -/
def frobeniusMultiplicativityCorrectionAction {R : Type*} [Group R]
    (τ₁ τ₄ : R) : Fin 3 → R :=
  ![τ₄, τ₁, τ₄]

section correctionActionDegrees

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- All three actual correction actions have normalized degree zero, as
required by the universal norm-descent lemma. -/
theorem frobeniusMultiplicativityCorrectionAction_mem_degreeKernel
    (D : DegreeData G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ₁ σ₂ : D.FrobeniusElements K L hLK)
    (hφ : D.frobeniusExponent K L hLK φ = 1) :
    let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
      (D.frobeniusExponent K L hLK σ₁)
    let τ₁ := D.frobeniusActionRemainder K L hLK φ σ₁
    let τ₄ := D.frobeniusActionRemainder K L hLK φ σ₄
    ∀ i : Fin 3,
      frobeniusMultiplicativityCorrectionAction τ₁ τ₄ i ∈
        (D.extensionNormalizedDegreeContinuous K L hLK).toMonoidHom.ker := by
  dsimp only
  let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
    (D.frobeniusExponent K L hLK σ₁)
  let τ₁ := D.frobeniusActionRemainder K L hLK φ σ₁
  let τ₄ := D.frobeniusActionRemainder K L hLK φ σ₄
  have hτ₁ := D.frobeniusActionRemainder_mem_degreeKernel
    K L hLK φ σ₁ hφ
  have hτ₄ := D.frobeniusActionRemainder_mem_degreeKernel
    K L hLK φ σ₄ hφ
  intro i
  fin_cases i
  · exact hτ₄
  · exact hτ₁
  · exact hτ₄

end DegreeData

end correctionActionDegrees

/-- Explicit left-action form of the group-ring identity, with the factor
order and the first two terms arranged as they occur in `(*)`. -/
theorem frobeniusMultiplicativity_actionDifference_eq_correctionSum
    {R : IntegralRepGroupType} [Group R] (B : Rep ℤ R)
    (τ₁ τ₄ : R) (p₁ p₃ p₄ : B.V) :
    (B.ρ τ₄ p₄ - p₄) + (B.ρ τ₁ p₁ - p₁) +
        (p₃ - B.ρ (τ₄ * τ₁) p₃) =
      ∑ i : Fin 3,
        (B.ρ (frobeniusMultiplicativityCorrectionAction τ₁ τ₄ i)
          (frobeniusMultiplicativityCorrectionTerm B τ₁ p₁ p₃ p₄ i) -
          frobeniusMultiplicativityCorrectionTerm B τ₁ p₁ p₃ p₄ i) := by
  have hmul : B.ρ (τ₄ * τ₁) p₃ = B.ρ τ₄ (B.ρ τ₁ p₃) := by
    rw [map_mul]
    rfl
  rw [hmul]
  simp [frobeniusMultiplicativityCorrectionAction,
    frobeniusMultiplicativityCorrectionTerm, Fin.sum_univ_succ, map_sub]
  abel

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.FrobeniusPowerSumRelation
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# The Frobenius power-sum relation for reciprocity multiplicativity

This file proves the three-term action identity obtained from the Frobenius
action remainders and their associated fixed-field prime elements.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The three Frobenius power sums attached to `σ₁`, `σ₁σ₂`, and the
left-action conjugate of `σ₂` satisfy the action-difference relation used by
universal norm descent. -/
theorem frobeniusPowerSum_mul_action_sub (D : DegreeData G) (A : Rep ℤ G)
    [IsTopologicalGroup G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    (φ σ₁ σ₂ : D.FrobeniusElements K L hLK)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ₁))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK (σ₁ * σ₂)))
    (π₄ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ₂
          (D.frobeniusExponent K L hLK σ₁)))) :
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
      (D.frobeniusExponent K L hLK σ₁)
    let p₁ := fixedFieldInclusion A
      (D.frobeniusFixedField K L hLK σ₁)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField K L hLK σ₁) π₁
    let p₃ := fixedFieldInclusion A
      (D.frobeniusFixedField K L hLK σ₃)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField K L hLK σ₃) π₃
    let p₄ := fixedFieldInclusion A
      (D.frobeniusFixedField K L hLK σ₄)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField K L hLK σ₄) π₄
    let τ₁ := D.frobeniusActionRemainder K L hLK φ σ₁
    let τ₄ := D.frobeniusActionRemainder K L hLK φ σ₄
    let u := D.frobeniusPowerSum A K.field L hLK φ.1
        (D.frobeniusExponent K L hLK σ₄) p₄ +
      D.frobeniusPowerSum A K.field L hLK φ.1
        (D.frobeniusExponent K L hLK σ₁) p₁ -
      D.frobeniusPowerSum A K.field L hLK φ.1
        (D.frobeniusExponent K L hLK σ₃) p₃
    D.frobeniusQuotientAction A K.field L hLK φ.1 u - u =
      (D.frobeniusQuotientAction A K.field L hLK τ₄ p₄ - p₄) +
      (D.frobeniusQuotientAction A K.field L hLK τ₁ p₁ - p₁) +
      (p₃ - D.frobeniusQuotientAction A K.field L hLK (τ₄ * τ₁) p₃) := by
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
    (D.frobeniusExponent K L hLK σ₁)
  let p₁ := fixedFieldInclusion A
    (D.frobeniusFixedField K L hLK σ₁)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ₁) π₁
  let p₃ := fixedFieldInclusion A
    (D.frobeniusFixedField K L hLK σ₃)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ₃) π₃
  let p₄ := fixedFieldInclusion A
    (D.frobeniusFixedField K L hLK σ₄)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ₄) π₄
  let s₁ := D.frobeniusPowerSum A K.field L hLK φ.1
    (D.frobeniusExponent K L hLK σ₁) p₁
  let s₃ := D.frobeniusPowerSum A K.field L hLK φ.1
    (D.frobeniusExponent K L hLK σ₃) p₃
  let s₄ := D.frobeniusPowerSum A K.field L hLK φ.1
    (D.frobeniusExponent K L hLK σ₄) p₄
  let τ₁ := D.frobeniusActionRemainder K L hLK φ σ₁
  let τ₃ := D.frobeniusActionRemainder K L hLK φ σ₃
  let τ₄ := D.frobeniusActionRemainder K L hLK φ σ₄
  have h₁ :
      D.frobeniusQuotientAction A K.field L hLK τ₁ p₁ =
        D.frobeniusQuotientAction A K.field L hLK
          (φ.1 ^ D.frobeniusExponent K L hLK σ₁) p₁ := by
    exact D.frobeniusActionRemainder_apply_fixedField
      A K L hLK φ σ₁ π₁
  have h₃ :
      D.frobeniusQuotientAction A K.field L hLK τ₃ p₃ =
        D.frobeniusQuotientAction A K.field L hLK
          (φ.1 ^ D.frobeniusExponent K L hLK σ₃) p₃ := by
    exact D.frobeniusActionRemainder_apply_fixedField
      A K L hLK φ σ₃ π₃
  have h₄ :
      D.frobeniusQuotientAction A K.field L hLK τ₄ p₄ =
        D.frobeniusQuotientAction A K.field L hLK
          (φ.1 ^ D.frobeniusExponent K L hLK σ₄) p₄ := by
    exact D.frobeniusActionRemainder_apply_fixedField
      A K L hLK φ σ₄ π₄
  have hτ : τ₃ = τ₄ * τ₁ := by
    exact D.frobeniusActionRemainder_mul K L hLK φ σ₁ σ₂
  change
    D.frobeniusQuotientAction A K.field L hLK φ.1
          (s₄ + s₁ - s₃) - (s₄ + s₁ - s₃) =
      (D.frobeniusQuotientAction A K.field L hLK τ₄ p₄ - p₄) +
        (D.frobeniusQuotientAction A K.field L hLK τ₁ p₁ - p₁) +
        (p₃ -
          D.frobeniusQuotientAction A K.field L hLK (τ₄ * τ₁) p₃)
  have hmap :
      D.frobeniusQuotientAction A K.field L hLK φ.1 (s₄ + s₁ - s₃) =
        D.frobeniusQuotientAction A K.field L hLK φ.1 s₄ +
          D.frobeniusQuotientAction A K.field L hLK φ.1 s₁ -
          D.frobeniusQuotientAction A K.field L hLK φ.1 s₃ := by
    change
      D.frobeniusQuotientActionLinearMap A K.field L hLK φ.1
          (s₄ + s₁ - s₃) =
        D.frobeniusQuotientActionLinearMap A K.field L hLK φ.1 s₄ +
          D.frobeniusQuotientActionLinearMap A K.field L hLK φ.1 s₁ -
          D.frobeniusQuotientActionLinearMap A K.field L hLK φ.1 s₃
    rw [map_sub, map_add]
  rw [hmap]
  calc
    _ =
        (D.frobeniusQuotientAction A K.field L hLK φ.1 s₄ - s₄) +
          (D.frobeniusQuotientAction A K.field L hLK φ.1 s₁ - s₁) -
          (D.frobeniusQuotientAction A K.field L hLK φ.1 s₃ - s₃) := by
      abel
    _ =
        (D.frobeniusQuotientAction A K.field L hLK
            (φ.1 ^ D.frobeniusExponent K L hLK σ₄) p₄ - p₄) +
          (D.frobeniusQuotientAction A K.field L hLK
            (φ.1 ^ D.frobeniusExponent K L hLK σ₁) p₁ - p₁) -
          (D.frobeniusQuotientAction A K.field L hLK
            (φ.1 ^ D.frobeniusExponent K L hLK σ₃) p₃ - p₃) := by
      dsimp only [s₁, s₃, s₄]
      rw [D.frobeniusPowerSum_action_sub,
        D.frobeniusPowerSum_action_sub,
        D.frobeniusPowerSum_action_sub]
    _ =
        (D.frobeniusQuotientAction A K.field L hLK τ₄ p₄ - p₄) +
          (D.frobeniusQuotientAction A K.field L hLK τ₁ p₁ - p₁) +
          (p₃ -
            D.frobeniusQuotientAction A K.field L hLK (τ₄ * τ₁) p₃) := by
      rw [← h₄, ← h₁, ← h₃, hτ]
      abel

end DegreeData

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.FiniteStageCorrections
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Finite-stage correction terms for reciprocity multiplicativity

This file proves that the alternating Frobenius power sum and each coefficient
of the three-term correction identity are genuine finite-stage units.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- The alternating Frobenius power sum used in multiplicativity is a genuine
finite-stage unit. Splitting the long sum into two blocks expresses it as
power sums of differences of prime elements. -/
theorem frobeniusPowerSum_alternating_mem_infiniteUnitAddSubgroup
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ σ₁ σ₂ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ₁))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (σ₁ * σ₂)))
    (π₄ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (D.frobeniusActionConjugate (K.toFiniteResidueAbstractField D)
          L hLK φ σ₂
          (D.frobeniusExponent (K.toFiniteResidueAbstractField D)
            L hLK σ₁))))
    (hπ₁ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma1 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₁,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₁⟩
      v.IsPrimeElement Sigma1 π₁)
    (hπ₃ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma3 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK (σ₁ * σ₂),
          D.frobeniusFixedField_absoluteFinite K L hLK (σ₁ * σ₂)⟩
      v.IsPrimeElement Sigma3 π₃)
    (hπ₄ :
      let KR := K.toFiniteResidueAbstractField D
      let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
        (D.frobeniusExponent KR L hLK σ₁)
      let Sigma4 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₄,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₄⟩
      v.IsPrimeElement Sigma4 π₄) :
    let KR := K.toFiniteResidueAbstractField D
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
      (D.frobeniusExponent KR L hLK σ₁)
    let p₁ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₁)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
    let p₃ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₃)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
    let p₄ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₄)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
    let u := D.frobeniusPowerSum A KR.field L hLK φ.1
        (D.frobeniusExponent KR L hLK σ₄) p₄ +
      D.frobeniusPowerSum A KR.field L hLK φ.1
        (D.frobeniusExponent KR L hLK σ₁) p₁ -
      D.frobeniusPowerSum A KR.field L hLK φ.1
        (D.frobeniusExponent KR L hLK σ₃) p₃
    u ∈ v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
    (D.frobeniusExponent KR L hLK σ₁)
  let p₁ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₁)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
  let p₃ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₃)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
  let p₄ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₄)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
  let n₁ := D.frobeniusExponent KR L hLK σ₁
  let n₃ := D.frobeniusExponent KR L hLK σ₃
  let n₄ := D.frobeniusExponent KR L hLK σ₄
  let U := v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
    (D.maximalUnramifiedField_le_of_le hLK)
  have h₄₃ : p₄ - p₃ ∈ U := by
    exact D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₄ σ₃ π₄ π₃ hπ₄ hπ₃
  have h₁₃ : p₁ - p₃ ∈ U := by
    exact D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₁ σ₃ π₁ π₃ hπ₁ hπ₃
  have h₃action : p₃ - D.frobeniusQuotientAction A KR.field L hLK
      (φ.1 ^ n₄) p₃ ∈ U := by
    exact D.frobeniusPrime_actionDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₃ π₃ hπ₃ (φ.1 ^ n₄)
  have h₁shift : p₁ - D.frobeniusQuotientAction A KR.field L hLK
      (φ.1 ^ n₄) p₃ ∈ U := by
    have heq : p₁ - D.frobeniusQuotientAction A KR.field L hLK
        (φ.1 ^ n₄) p₃ = (p₁ - p₃) +
          (p₃ - D.frobeniusQuotientAction A KR.field L hLK
            (φ.1 ^ n₄) p₃) := by
      abel
    rw [heq]
    exact U.add_mem h₁₃ h₃action
  have hn₃ : n₃ = n₄ + n₁ := by
    simp [n₁, n₃, n₄, σ₃, σ₄, Nat.add_comm]
  let u := D.frobeniusPowerSum A KR.field L hLK φ.1 n₄ p₄ +
    D.frobeniusPowerSum A KR.field L hLK φ.1 n₁ p₁ -
    D.frobeniusPowerSum A KR.field L hLK φ.1 n₃ p₃
  have huEq : u =
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₄ (p₄ - p₃) +
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₁
        (p₁ - D.frobeniusQuotientAction A KR.field L hLK
          (φ.1 ^ n₄) p₃) := by
    dsimp [u]
    rw [D.frobeniusPowerSum_sub_universalNormDescent,
      D.frobeniusPowerSum_sub_universalNormDescent, hn₃,
      D.frobeniusPowerSum_add]
    abel
  have hsum₄₃ : D.frobeniusPowerSum A KR.field L hLK φ.1 n₄
      (p₄ - p₃) ∈ U :=
    v.frobeniusPowerSum_mem_infiniteUnit_universalNormDescent
      K L hLK φ.1 n₄ (p₄ - p₃) h₄₃
  have hsum₁ : D.frobeniusPowerSum A KR.field L hLK φ.1 n₁
      (p₁ - D.frobeniusQuotientAction A KR.field L hLK
        (φ.1 ^ n₄) p₃) ∈ U :=
    v.frobeniusPowerSum_mem_infiniteUnit_universalNormDescent
      K L hLK φ.1 n₁ _ h₁shift
  rw [show D.frobeniusPowerSum A KR.field L hLK φ.1 n₄ p₄ +
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₁ p₁ -
      D.frobeniusPowerSum A KR.field L hLK φ.1 n₃ p₃ = u from rfl,
    huEq]
  exact U.add_mem hsum₄₃ hsum₁

/-- Each of the three correction coefficients in the group-ring
identity is a finite-stage unit.  In the left-action translation the
product is `τ₄τ₁`, so the third coefficient is `p₃-τ₁p₃`; it is
acted on by `τ₄` in `frobeniusMultiplicativityCorrectionAction`. -/
theorem frobeniusCorrectionTerms_mem_infiniteUnitAddSubgroup
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ σ₁ σ₂ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ₁))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (σ₁ * σ₂)))
    (π₄ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (D.frobeniusActionConjugate (K.toFiniteResidueAbstractField D)
          L hLK φ σ₂
          (D.frobeniusExponent (K.toFiniteResidueAbstractField D)
            L hLK σ₁))))
    (hπ₁ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma1 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₁,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₁⟩
      v.IsPrimeElement Sigma1 π₁)
    (hπ₃ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma3 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK (σ₁ * σ₂),
          D.frobeniusFixedField_absoluteFinite K L hLK (σ₁ * σ₂)⟩
      v.IsPrimeElement Sigma3 π₃)
    (hπ₄ :
      let KR := K.toFiniteResidueAbstractField D
      let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
        (D.frobeniusExponent KR L hLK σ₁)
      let Sigma4 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₄,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₄⟩
      v.IsPrimeElement Sigma4 π₄) :
    let KR := K.toFiniteResidueAbstractField D
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
      (D.frobeniusExponent KR L hLK σ₁)
    let p₁ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₁)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
    let p₃ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₃)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
    let p₄ := fixedFieldInclusion A
      (D.frobeniusFixedField KR L hLK σ₄)
      (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
    let τ₁ := D.frobeniusActionRemainder KR L hLK φ σ₁
    ∀ i : Fin 3,
      (![p₄ - p₃, p₁ - p₃,
          p₃ - D.frobeniusQuotientAction A KR.field L hLK τ₁ p₃] :
        Fin 3 → ambientFixedAddSubgroup A
          (D.maximalUnramifiedField L)) i ∈
        v.infiniteUnitAddSubgroup (D.maximalUnramifiedField L) K
      (D.maximalUnramifiedField_le_of_le hLK) := by
  dsimp only
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.frobeniusActionConjugate KR L hLK φ σ₂
    (D.frobeniusExponent KR L hLK σ₁)
  let p₁ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₁)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₁) π₁
  let p₃ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₃)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₃) π₃
  let p₄ := fixedFieldInclusion A
    (D.frobeniusFixedField KR L hLK σ₄)
    (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField KR L hLK σ₄) π₄
  let τ₁ := D.frobeniusActionRemainder KR L hLK φ σ₁
  have h₄₃ := D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
    A v K L hLK σ₄ σ₃ π₄ π₃ hπ₄ hπ₃
  have h₁₃ := D.frobeniusPrimeDifference_mem_infiniteUnitAddSubgroup
    A v K L hLK σ₁ σ₃ π₁ π₃ hπ₁ hπ₃
  have h₃action :=
    D.frobeniusPrime_actionDifference_mem_infiniteUnitAddSubgroup
      A v K L hLK σ₃ π₃ hπ₃ τ₁
  intro i
  fin_cases i
  · change p₄ - p₃ ∈ _
    exact h₄₃
  · change p₁ - p₃ ∈ _
    exact h₁₃
  · change p₃ - D.frobeniusQuotientAction A KR.field L hLK τ₁ p₃ ∈ _
    exact h₃action


end DegreeData

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.CanonicalUnramifiedNormQuotient
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

namespace ClassFormation

open KummerTheory

open CyclicCohomology

/-!
# The abstract reciprocity construction: the canonical unramified valuation quotient

the valuation-quotient axiom supplies the order of `Z / nZ`.  The construction then uses the
canonical reduction inherited from `Z ⊆ ℤ̂`, rather than an arbitrary
isomorphism with `ℤ / nℤ`.  This file constructs that canonical map and
proves directly that it induces the unramified norm-quotient isomorphism
used in the unramified norm-quotient equivalence.
-/

noncomputable section

-- Mathlib's `Rep ℤ G` currently fixes the acting group to universe zero.
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]
variable {D : DegreeData G} {A : Rep ℤ G}

namespace ValuationData

/-- Reduction modulo `n` restricted to the actual value subgroup
`Z ⊆ ℤ̂`. -/
def canonicalValueReduction
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    v.valueGroup →+ ZMod n :=
  v.valueModulo n hn

/-- The canonical value reduction sends the unit element to zero. -/
@[simp]
theorem canonicalValueReduction_one
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    v.canonicalValueReduction n hn v.oneValue = 1 := by
  change zHatReduction n hn (1 : ZHat) = 1
  rfl

/-- The canonical value reduction onto the residue-degree quotient is surjective. -/
theorem canonicalValueReduction_surjective
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (v.canonicalValueReduction n hn) :=
  v.valueModulo_surjective n hn

/-- Canonical reduction descended to `Z / nZ`. -/
def canonicalValueQuotientHom
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    (v.valueGroup ⧸ nsmulWithin v.valueGroup n) →+ ZMod n :=
  v.canonicalQuotientMap n hn

/-- The quotient homomorphism evaluates on a coset through canonical value reduction. -/
@[simp]
theorem canonicalValueQuotientHom_mk
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n)
    (z : v.valueGroup) :
    v.canonicalValueQuotientHom n hn
      (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n) z) =
        v.canonicalValueReduction n hn z := by
  rfl

/-- The induced canonical value map on the quotient is surjective. -/
theorem canonicalValueQuotientHom_surjective
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    Function.Surjective (v.canonicalValueQuotientHom n hn) :=
  (v.canonical_value_quotient_bijective n hn).2

/-- The canonical isomorphism `Z / nZ ≃ ℤ / nℤ` from the valuation-quotient axiom. -/
def canonicalValueQuotientEquiv
    (v : ValuationData D A) (n : ℕ) (hn : 0 < n) :
    (v.valueGroup ⧸ nsmulWithin v.valueGroup n) ≃+ ZMod n :=
  v.cyclic_value_quotients n hn

/-- Canonical valuation modulo `[L : K]` on `A_K`. -/
def canonicalUnramifiedValuationHom
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G) :
    ambientFixedAddSubgroup A E.base.field →+ ZMod (E.degree : ℕ) :=
  (v.canonicalValueReduction (E.degree : ℕ) E.degree.property).comp
    (v.valuationAt E.base)

theorem finiteNormSubgroup_le_canonicalUnramifiedValuationHom_ker
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D) :
    finiteNormSubgroup A E.base.field E.field.field E.below ≤
      (v.canonicalUnramifiedValuationHom E).ker := by
  rintro _ ⟨a, rfl⟩
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  have htower := v.normalizedValuation_tower E a
  have hresidueDegree :
      ((E.toFiniteResidueAbstractExtension D).residueDegree : ℕ) =
        (E.degree : ℕ) := by
    exact E.residueDegree_eq_degree_of_isUnramified D hUnramified
  dsimp only at htower
  rw [hresidueDegree] at htower
  have htower' :
      n • ((v.valuationAt E.field a : v.valueGroup) : ZHat) =
        ((v.valuationAt E.base
          (relativeNorm A E.base.field E.field.field E.below a) :
          v.valueGroup) : ZHat) := by
    simpa [n] using htower
  change zHatReduction n hn
      (v.valuationAt E.base
        (relativeNorm A E.base.field E.field.field E.below a) : ZHat) = 0
  rw [← htower', map_nsmul]
  simp [n]

/-- The canonical valuation induced on the finite unramified norm
quotient. -/
def canonicalUnramifiedNormQuotientValuation
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D) :
    FiniteNormQuotient A E.base.field E.field.field E.below →+
      ZMod (E.degree : ℕ) :=
  finiteNormQuotientLift A E.base.field E.field.field E.below
    (v.canonicalUnramifiedValuationHom E)
    (v.finiteNormSubgroup_le_canonicalUnramifiedValuationHom_ker
      E hUnramified)

/-- Valuation sends a finite norm class to its canonical unramified quotient value. -/
@[simp]
theorem canonicalUnramifiedNormQuotientValuation_finiteNormClass
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D)
    (a : ambientFixedAddSubgroup A E.base.field) :
    v.canonicalUnramifiedNormQuotientValuation E hUnramified
      (finiteNormClass A E.base.field E.field.field E.below a) =
        v.canonicalUnramifiedValuationHom E a := by
  rfl

/-- The valuation map from the unramified norm quotient is surjective. -/
theorem canonicalUnramifiedNormQuotientValuation_surjective
    (v : ValuationData D A) (E : FiniteAbstractFieldExtension G)
    (hUnramified : E.IsUnramified D) :
    Function.Surjective
      (v.canonicalUnramifiedNormQuotientValuation E hUnramified) := by
  intro z
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  obtain ⟨w, hw⟩ := v.canonicalValueReduction_surjective n hn z
  obtain ⟨a, ha⟩ := v.normalizedValuation_surjective E.base w
  refine ⟨finiteNormClass A E.base.field E.field.field E.below a, ?_⟩
  rw [v.canonicalUnramifiedNormQuotientValuation_finiteNormClass]
  change v.canonicalValueReduction n hn (v.valuationAt E.base a) = z
  rw [ha]
  exact hw

/-- The valuation map separates classes in the unramified norm quotient. -/
theorem canonicalUnramifiedNormQuotientValuation_injective
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (E : FiniteAbstractFieldExtension G)
    (hnormal : (extensionSubgroup
      E.base.field E.field.field E.below).Normal)
    (hUnramified : E.IsUnramified D) :
    Function.Injective
      (v.canonicalUnramifiedNormQuotientValuation E hUnramified) := by
  let := hnormal
  let n := (E.degree : ℕ)
  let hn : 0 < n := E.degree.property
  have hkernel : ∀ q : FiniteNormQuotient A E.base.field
      E.field.field E.below,
      v.canonicalUnramifiedNormQuotientValuation E hUnramified q = 0 →
        q = 0 := by
    intro q
    refine FiniteNormQuotient.induction_on A E.base.field E.field.field
      E.below q ?_
    intro a ha
    change v.canonicalValueReduction n hn (v.valuationAt E.base a) = 0 at ha
    have hqValue :
        (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)
          (v.valuationAt E.base a)) = 0 := by
      apply (v.canonicalValueQuotientEquiv n hn).injective
      change v.canonicalValueQuotientHom n hn
          (QuotientAddGroup.mk' (nsmulWithin v.valueGroup n)
            (v.valuationAt E.base a)) =
        v.canonicalValueQuotientHom n hn 0
      rw [v.canonicalValueQuotientHom_mk, ha, map_zero]
    obtain ⟨z, haz⟩ :=
      (QuotientAddGroup.eq_zero_iff (v.valuationAt E.base a)).1 hqValue
    have haz' : v.valuationAt E.base a = n • z := haz.symm
    obtain ⟨b, hb⟩ := v.normalizedValuation_surjective E.field z
    let normb : ambientFixedAddSubgroup A E.base.field :=
      relativeNorm A E.base.field E.field.field E.below b
    have htower := v.normalizedValuation_tower E b
    have hresidueDegree :
        ((E.toFiniteResidueAbstractExtension D).residueDegree : ℕ) =
          (E.degree : ℕ) := by
      exact E.residueDegree_eq_degree_of_isUnramified D hUnramified
    dsimp only at htower
    rw [hresidueDegree] at htower
    have hnormb : v.valuationAt E.base normb = n • z := by
      apply Subtype.ext
      calc
        ((v.valuationAt E.base normb : v.valueGroup) : ZHat) =
            n • ((v.valuationAt E.field b : v.valueGroup) : ZHat) := htower.symm
        _ = n • ((z : v.valueGroup) : ZHat) := by rw [hb]
        _ = (((n • z : v.valueGroup)) : ZHat) := rfl
    let u : v.unitAddSubgroup E.base :=
      ⟨a - normb, by
        rw [v.mem_unitAddSubgroup_iff, map_sub, haz', hnormb, sub_self]⟩
    let KR := E.base.toFiniteResidueAbstractField D
    let hnormalKR :
        (extensionSubgroup KR.field E.field.field E.below).Normal := by
      change (extensionSubgroup E.base.field E.field.field E.below).Normal
      exact hnormal
    let hfiniteKR : Finite
        (KR.field.toSubgroup ⧸
          extensionSubgroup KR.field E.field.field E.below) := by
      change Finite (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field E.field.field E.below)
      exact E.finiteQuotient
    obtain ⟨g, hg⟩ :=
      D.exists_quotient_generator_of_unramified
        KR E.field.field E.below hUnramified
    let : Fintype (E.base.field.toSubgroup ⧸
        extensionSubgroup E.base.field E.field.field E.below) :=
      Fintype.ofFinite _
    let Euc : FiniteUnramifiedCyclicExtension D E.base :=
      { field := E.field.field
        below := E.below
        normal := hnormal
        finite := E.finiteQuotient
        generator := g
        generates := hg
        unramified := by
          change E.IsUnramified D
          exact hUnramified }
    have hzero :
        CategoryTheory.Limits.IsZero
            (tateCohomology (Euc.unitRepresentation v) 0) ∧
          CategoryTheory.Limits.IsZero
            (tateCohomology (Euc.unitRepresentation v) (-1)) :=
      hAxiom E.base Euc
    obtain ⟨ε, hε⟩ :=
      v.exists_unit_relativeNorm_eq_of_tateHZero_isZero
        Euc.toFiniteAbstractFieldExtension Euc.normal
          Euc.toFiniteAbstractFieldExtension_isUnramified
          g hg hzero.1 u
    change v.unitAddSubgroup E.field at ε
    change relativeNorm A E.base.field E.field.field E.below ε.1 = u.1 at hε
    apply (finiteNormClass_eq_zero_iff A E.base.field E.field.field
      E.below a).2
    refine ⟨b + ε.1, ?_⟩
    rw [map_add, hε]
    change normb + (a - normb) = a
    abel
  intro x y hxy
  apply sub_eq_zero.mp
  apply hkernel
  rw [map_sub, hxy, sub_self]

/-- Canonical form of the valuation isomorphism in the unramified norm-quotient equivalence. -/
def canonicalUnramifiedNormQuotientEquiv
    (v : ValuationData D A) (hAxiom : SatisfiesUnramifiedUnitCohomology D v)
    (E : FiniteAbstractFieldExtension G)
    (hnormal : (extensionSubgroup
      E.base.field E.field.field E.below).Normal)
    (hUnramified : E.IsUnramified D) :
    FiniteNormQuotient A E.base.field E.field.field E.below ≃+
      ZMod (E.degree : ℕ) :=
  AddEquiv.ofBijective
    (v.canonicalUnramifiedNormQuotientValuation E hUnramified)
    ⟨v.canonicalUnramifiedNormQuotientValuation_injective
      hAxiom E hnormal hUnramified,
     v.canonicalUnramifiedNormQuotientValuation_surjective
      E hUnramified⟩

end ValuationData

end
end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.NormClassRelation
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# Norm-class relations for reciprocity multiplicativity

This file passes the alternating Frobenius power-sum norm relation to the
maximal-unramified norm quotient and then to the reciprocity map.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory

variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- Applying the relative norm from the maximal unramified extension to the
alternating Frobenius power sum gives the alternating sum of the three
finite fixed-field norms. -/
theorem relativeNorm_frobeniusPowerSum_alternating
    (D : DegreeData G) (A : Rep ℤ G)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (φ σ₁ σ₂ : D.FrobeniusElements K L hLK)
    (hφ : D.frobeniusExponent K L hLK φ = 1)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK σ₁))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK (σ₁ * σ₂)))
    (π₄ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField K L hLK
        (D.frobeniusActionConjugate K L hLK φ σ₂
          (D.frobeniusExponent K L hLK σ₁)))) :
    let σ₃ := σ₁ * σ₂
    let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
      (D.frobeniusExponent K L hLK σ₁)
    let S₁ := D.frobeniusFixedField K L hLK σ₁
    let S₃ := D.frobeniusFixedField K L hLK σ₃
    let S₄ := D.frobeniusFixedField K L hLK σ₄
    let hS₁K := D.frobeniusFixedField_le K L hLK σ₁
    let hS₃K := D.frobeniusFixedField_le K L hLK σ₃
    let hS₄K := D.frobeniusFixedField_le K L hLK σ₄
    let p₁ := fixedFieldInclusion A S₁ (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField K L hLK σ₁) π₁
    let p₃ := fixedFieldInclusion A S₃ (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField K L hLK σ₃) π₃
    let p₄ := fixedFieldInclusion A S₄ (D.maximalUnramifiedField L)
      (D.fieldInertia_le_frobeniusFixedField K L hLK σ₄) π₄
    let u := D.frobeniusPowerSum A K.field L hLK φ.1
        (D.frobeniusExponent K L hLK σ₄) p₄ +
      D.frobeniusPowerSum A K.field L hLK φ.1
        (D.frobeniusExponent K L hLK σ₁) p₁ -
      D.frobeniusPowerSum A K.field L hLK φ.1
        (D.frobeniusExponent K L hLK σ₃) p₃
    letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S₁ hS₁K) :=
      D.frobeniusFixedField_finite K L hLK σ₁
    letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S₃ hS₃K) :=
      D.frobeniusFixedField_finite K L hLK σ₃
    letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S₄ hS₄K) :=
      D.frobeniusFixedField_finite K L hLK σ₄
    letI : Finite
        ((D.maximalUnramifiedField K.field).toSubgroup ⧸
          extensionSubgroup (D.maximalUnramifiedField K.field)
            (D.maximalUnramifiedField L)
            (D.maximalUnramifiedField_mono hLK)) :=
      D.maximalUnramifiedExtension_finite K.field L hLK
    ((relativeNorm A (D.maximalUnramifiedField K.field)
      (D.maximalUnramifiedField L) (D.maximalUnramifiedField_mono hLK) u :
        ambientFixedAddSubgroup A (D.maximalUnramifiedField K.field)) : A.V) =
      ((relativeNorm A K.field S₄ hS₄K π₄ +
        relativeNorm A K.field S₁ hS₁K π₁ -
        relativeNorm A K.field S₃ hS₃K π₃ :
          ambientFixedAddSubgroup A K.field) : A.V) := by
  dsimp only
  let σ₃ := σ₁ * σ₂
  let σ₄ := D.frobeniusActionConjugate K L hLK φ σ₂
    (D.frobeniusExponent K L hLK σ₁)
  let S₁ := D.frobeniusFixedField K L hLK σ₁
  let S₃ := D.frobeniusFixedField K L hLK σ₃
  let S₄ := D.frobeniusFixedField K L hLK σ₄
  let hS₁K := D.frobeniusFixedField_le K L hLK σ₁
  let hS₃K := D.frobeniusFixedField_le K L hLK σ₃
  let hS₄K := D.frobeniusFixedField_le K L hLK σ₄
  let p₁ := fixedFieldInclusion A S₁ (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ₁) π₁
  let p₃ := fixedFieldInclusion A S₃ (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ₃) π₃
  let p₄ := fixedFieldInclusion A S₄ (D.maximalUnramifiedField L)
    (D.fieldInertia_le_frobeniusFixedField K L hLK σ₄) π₄
  let s₁ := D.frobeniusPowerSum A K.field L hLK φ.1
    (D.frobeniusExponent K L hLK σ₁) p₁
  let s₃ := D.frobeniusPowerSum A K.field L hLK φ.1
    (D.frobeniusExponent K L hLK σ₃) p₃
  let s₄ := D.frobeniusPowerSum A K.field L hLK φ.1
    (D.frobeniusExponent K L hLK σ₄) p₄
  let u := s₄ + s₁ - s₃
  let hS₁finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S₁ hS₁K) :=
    D.frobeniusFixedField_finite K L hLK σ₁
  let hS₃finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S₃ hS₃K) :=
    D.frobeniusFixedField_finite K L hLK σ₃
  let hS₄finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S₄ hS₄K) :=
    D.frobeniusFixedField_finite K L hLK σ₄
  let hIfinite : Finite
      ((D.maximalUnramifiedField K.field).toSubgroup ⧸
        extensionSubgroup (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L)
          (D.maximalUnramifiedField_mono hLK)) :=
    D.maximalUnramifiedExtension_finite K.field L hLK
  have h₁ := (D.frobeniusNormIdentities A K L hLK φ σ₁ hφ π₁).1
  have h₃ := (D.frobeniusNormIdentities A K L hLK φ σ₃ hφ π₃).1
  have h₄ := (D.frobeniusNormIdentities A K L hLK φ σ₄ hφ π₄).1
  let N := relativeNorm A (D.maximalUnramifiedField K.field)
    (D.maximalUnramifiedField L) (D.maximalUnramifiedField_mono hLK)
  change ((N (s₄ + s₁ - s₃) :
      ambientFixedAddSubgroup A (D.maximalUnramifiedField K.field)) : A.V) = _
  rw [map_sub, map_add]
  change (N s₄).1 + (N s₁).1 - (N s₃).1 = _
  rw [← h₄, ← h₁, ← h₃]
  rfl

/-- Final quotient step in reciprocity multiplicativity.  Once the maximal-unramified
norm of `u` descends to a universal norm in `A_K`, the alternating norm
relation is exactly the desired equality of reciprocity classes. -/
theorem maximalUnramifiedNormClass_add_eq_of_relativeNorm
    (D : DegreeData G) (A : Rep ℤ G)
    (K : FiniteResidueAbstractField D) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    [Finite
      ((D.maximalUnramifiedField K.field).toSubgroup ⧸
        extensionSubgroup (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L)
          (D.maximalUnramifiedField_mono hLK))]
    (r₁ r₂ r₃ : ambientFixedAddSubgroup A K.field)
    (u : ambientFixedAddSubgroup A (D.maximalUnramifiedField L))
    (hnorm :
      ((relativeNorm A (D.maximalUnramifiedField K.field)
        (D.maximalUnramifiedField L) (D.maximalUnramifiedField_mono hLK) u :
          ambientFixedAddSubgroup A (D.maximalUnramifiedField K.field)) : A.V) =
        ((r₁ + r₂ - r₃ : ambientFixedAddSubgroup A K.field) : A.V))
    (huniversal : ∃ aK : ambientFixedAddSubgroup A K.field,
      fixedFieldInclusion A K.field (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField_le K.field) aK =
        relativeNorm A (D.maximalUnramifiedField K.field)
          (D.maximalUnramifiedField L) (D.maximalUnramifiedField_mono hLK) u ∧
      aK ∈ D.maximalUnramifiedNormSubgroup A K.field L) :
    D.maximalUnramifiedNormClass A K.field L r₁ +
        D.maximalUnramifiedNormClass A K.field L r₂ =
      D.maximalUnramifiedNormClass A K.field L r₃ := by
  obtain ⟨aK, hdescend, haK⟩ := huniversal
  have hsum : r₁ + r₂ - r₃ = aK := by
    apply Subtype.ext
    exact hnorm.symm.trans (congrArg Subtype.val hdescend).symm
  have hmem : r₁ + r₂ - r₃ ∈
      D.maximalUnramifiedNormSubgroup A K.field L := by
    rw [hsum]
    exact haK
  have hzero := (D.maximalUnramifiedNormClass_eq_zero_iff
    A K.field L (r₁ + r₂ - r₃)).2 hmem
  rw [map_sub, map_add] at hzero
  exact sub_eq_zero.mp hzero

/-- Prime-choice independence converts an equality of the three explicit
norm classes into reciprocity multiplicativity's equality for the canonical reciprocity
map. -/
theorem reciprocityMap_mul_of_primeNormClass_eq
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (σ₁ σ₂ : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK)
    (π₁ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ₁))
    (π₂ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK σ₂))
    (π₃ : ambientFixedAddSubgroup A
      (D.frobeniusFixedField (K.toFiniteResidueAbstractField D) L hLK
        (σ₁ * σ₂)))
    (hπ₁ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma1 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₁,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₁⟩
      v.IsPrimeElement Sigma1 π₁)
    (hπ₂ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma2 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK σ₂,
          D.frobeniusFixedField_absoluteFinite K L hLK σ₂⟩
      v.IsPrimeElement Sigma2 π₂)
    (hπ₃ :
      let KR := K.toFiniteResidueAbstractField D
      let Sigma3 : FiniteAbstractField G :=
        ⟨D.frobeniusFixedField KR L hLK (σ₁ * σ₂),
          D.frobeniusFixedField_absoluteFinite K L hLK (σ₁ * σ₂)⟩
      v.IsPrimeElement Sigma3 π₃)
    (hclasses :
      let KR := K.toFiniteResidueAbstractField D
      let S₁ := D.frobeniusFixedField KR L hLK σ₁
      let S₂ := D.frobeniusFixedField KR L hLK σ₂
      let S₃ := D.frobeniusFixedField KR L hLK (σ₁ * σ₂)
      let hS₁K := D.frobeniusFixedField_le KR L hLK σ₁
      let hS₂K := D.frobeniusFixedField_le KR L hLK σ₂
      let hS₃K := D.frobeniusFixedField_le KR L hLK (σ₁ * σ₂)
      letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S₁ hS₁K) :=
        D.frobeniusFixedField_finite KR L hLK σ₁
      letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S₂ hS₂K) :=
        D.frobeniusFixedField_finite KR L hLK σ₂
      letI : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field S₃ hS₃K) :=
        D.frobeniusFixedField_finite KR L hLK (σ₁ * σ₂)
      D.maximalUnramifiedNormClass A K.field L
          (relativeNorm A K.field S₁ hS₁K π₁) +
        D.maximalUnramifiedNormClass A K.field L
          (relativeNorm A K.field S₂ hS₂K π₂) =
        D.maximalUnramifiedNormClass A K.field L
          (relativeNorm A K.field S₃ hS₃K π₃)) :
    D.reciprocityMap A v K L hLK (σ₁ * σ₂) =
      D.reciprocityMap A v K L hLK σ₁ +
        D.reciprocityMap A v K L hLK σ₂ := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let hS₁finite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field
      (D.frobeniusFixedField KR L hLK σ₁)
      (D.frobeniusFixedField_le KR L hLK σ₁)) :=
    D.frobeniusFixedField_finite KR L hLK σ₁
  let hS₂finite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field
      (D.frobeniusFixedField KR L hLK σ₂)
      (D.frobeniusFixedField_le KR L hLK σ₂)) :=
    D.frobeniusFixedField_finite KR L hLK σ₂
  let hS₃finite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field
      (D.frobeniusFixedField KR L hLK (σ₁ * σ₂))
      (D.frobeniusFixedField_le KR L hLK (σ₁ * σ₂))) :=
    D.frobeniusFixedField_finite KR L hLK (σ₁ * σ₂)
  have h₁ := D.reciprocityValueOfPrime_eq_reciprocityMap
    A v hAxiom K L hLK σ₁ π₁ hπ₁
  have h₂ := D.reciprocityValueOfPrime_eq_reciprocityMap
    A v hAxiom K L hLK σ₂ π₂ hπ₂
  have h₃ := D.reciprocityValueOfPrime_eq_reciprocityMap
    A v hAxiom K L hLK (σ₁ * σ₂) π₃ hπ₃
  rw [← h₃, ← h₁, ← h₂]
  simpa only [reciprocityValueOfPrime, KR,
    FiniteAbstractField.toFiniteResidueAbstractField] using hclasses.symm

end DegreeData

end

end ClassFormation

end

-- Begin source: ClassFieldTheory.AbstractClassFieldTheory.Reciprocity.Construction.MainMultiplicativity.ReciprocityMapMul
section











/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/








set_option autoImplicit false

/-!
# Multiplicativity of the abstract reciprocity map

This file assembles the Frobenius conjugation, finite-stage unit, correction
sum, and universal norm-descent results into reciprocity-map multiplicativity.
-/

universe u

namespace ClassFormation

open KummerTheory
open CyclicCohomology

noncomputable section

open CategoryTheory
open scoped BigOperators

section reciprocityMapMultiplicativity

/-!
Mathlib's `Rep ℤ G` requires its coefficient ring and acting group in the
same universe, so this representation-bearing portion has `G : IntegralRepGroupType`.
-/
variable {G : IntegralRepGroupType} [Group G] [TopologicalSpace G]

namespace DegreeData

/-- **reciprocity multiplicativity.** The reciprocity function is multiplicative on
Frobenius elements (written additively on the norm-class quotient).

This is the endpoint of the calculation: the
group-ring identity `(*)` supplies the hypothesis of the universal norm-descent lemma, whose
universal-unit norm descends the resulting norm relation to `K`. -/
theorem reciprocityMap_mul
    (D : DegreeData G) (A : Rep ℤ G) (v : ValuationData D A)
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hAxiom : v.SatisfiesUnramifiedUnitCohomology D)
    (K : FiniteAbstractField G) (L : ClosedSubgroup G)
    (hLK : L.toSubgroup ≤ K.field.toSubgroup)
    [hLnormal : (extensionSubgroup K.field L hLK).Normal]
    [hLfinite : Finite (K.field.toSubgroup ⧸ extensionSubgroup K.field L hLK)]
    (sigma1 sigma2 : D.FrobeniusElements
      (K.toFiniteResidueAbstractField D) L hLK) :
    D.reciprocityMap A v K L hLK (sigma1 * sigma2) =
      D.reciprocityMap A v K L hLK sigma1 +
        D.reciprocityMap A v K L hLK sigma2 := by
  let KR := K.toFiniteResidueAbstractField D
  let hLnormalKR : (extensionSubgroup KR.field L hLK).Normal := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLnormal
  let hLfiniteKR : Finite
      (KR.field.toSubgroup ⧸ extensionSubgroup KR.field L hLK) := by
    simpa only [KR, FiniteAbstractField.toFiniteResidueAbstractField] using hLfinite
  let phi := D.chosenDegreeOneFrobeniusElement KR L hLK
  have hphi : D.frobeniusExponent KR L hLK phi = 1 :=
    D.frobeniusExponent_chosenDegreeOneFrobeniusElement KR L hLK
  let sigma3 := sigma1 * sigma2
  let m := D.frobeniusExponent KR L hLK sigma1
  let sigma4 := D.frobeniusActionConjugate KR L hLK phi sigma2 m
  let S1 := D.frobeniusFixedField KR L hLK sigma1
  let S2 := D.frobeniusFixedField KR L hLK sigma2
  let S3 := D.frobeniusFixedField KR L hLK sigma3
  let S4 := D.frobeniusFixedField KR L hLK sigma4
  let hS1K := D.frobeniusFixedField_le KR L hLK sigma1
  let hS2K := D.frobeniusFixedField_le KR L hLK sigma2
  let hS3K := D.frobeniusFixedField_le KR L hLK sigma3
  let hS4K := D.frobeniusFixedField_le KR L hLK sigma4
  let hS1finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S1 hS1K) :=
    D.frobeniusFixedField_finite KR L hLK sigma1
  let hS2finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S2 hS2K) :=
    D.frobeniusFixedField_finite KR L hLK sigma2
  let hS3finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S3 hS3K) :=
    D.frobeniusFixedField_finite KR L hLK sigma3
  let hS4finite : Finite
      (K.field.toSubgroup ⧸ extensionSubgroup K.field S4 hS4K) :=
    D.frobeniusFixedField_finite KR L hLK sigma4
  let hS1absolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S1 (le_baseField S1)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK sigma1
  let hS2absolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S2 (le_baseField S2)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK sigma2
  let hS3absolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S3 (le_baseField S3)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK sigma3
  let hS4absolute : Finite ((baseField G).toSubgroup ⧸
      extensionSubgroup (baseField G) S4 (le_baseField S4)) :=
    D.frobeniusFixedField_absoluteFinite K L hLK sigma4
  let Sigma1 : FiniteAbstractField G := ⟨S1, hS1absolute⟩
  let Sigma2 : FiniteAbstractField G := ⟨S2, hS2absolute⟩
  let Sigma3 : FiniteAbstractField G := ⟨S3, hS3absolute⟩
  let pi1 : ambientFixedAddSubgroup A S1 := by
    simpa [Sigma1] using v.chosenPrimeElement Sigma1
  let pi2 : ambientFixedAddSubgroup A S2 := by
    simpa [Sigma2] using v.chosenPrimeElement Sigma2
  let pi3 : ambientFixedAddSubgroup A S3 := by
    simpa [Sigma3] using v.chosenPrimeElement Sigma3
  have hpi1 : v.IsPrimeElement Sigma1 pi1 := by
    simpa [Sigma1, pi1] using v.chosenPrimeElement_isPrime Sigma1
  have hpi2 : v.IsPrimeElement Sigma2 pi2 := by
    simpa [Sigma2, pi2] using v.chosenPrimeElement_isPrime Sigma2
  have hpi3 : v.IsPrimeElement Sigma3 pi3 := by
    simpa [Sigma3, pi3] using v.chosenPrimeElement_isPrime Sigma3
  obtain ⟨pi4, hpi4, hnorm42⟩ :=
    D.exists_primeElement_frobeniusActionConjugate_norm_eq A v K L hLK
      phi sigma2 m pi2 hpi2
  let E := D.maximalUnramifiedField L
  let I := D.maximalUnramifiedField KR.field
  let hEI := D.maximalUnramifiedField_mono hLK
  let p1 := fixedFieldInclusion A S1 E
    (D.fieldInertia_le_frobeniusFixedField KR L hLK sigma1) pi1
  let p3 := fixedFieldInclusion A S3 E
    (D.fieldInertia_le_frobeniusFixedField KR L hLK sigma3) pi3
  let p4 := fixedFieldInclusion A S4 E
    (D.fieldInertia_le_frobeniusFixedField KR L hLK sigma4) pi4
  let u := D.frobeniusPowerSum A KR.field L hLK phi.1
        (D.frobeniusExponent KR L hLK sigma4) p4 +
      D.frobeniusPowerSum A KR.field L hLK phi.1
        (D.frobeniusExponent KR L hLK sigma1) p1 -
      D.frobeniusPowerSum A KR.field L hLK phi.1
        (D.frobeniusExponent KR L hLK sigma3) p3
  let tau1 := D.frobeniusActionRemainder KR L hLK phi sigma1
  let tau4 := D.frobeniusActionRemainder KR L hLK phi sigma4
  let B := D.frobeniusQuotientRepresentation A KR.field L hLK
  let correction : Fin 3 → ambientFixedAddSubgroup A E :=
    frobeniusMultiplicativityCorrectionTerm B tau1 p1 p3 p4
  have hcorrectionMem : ∀ i : Fin 3,
      correction i ∈ v.infiniteUnitAddSubgroup E K
        (D.maximalUnramifiedField_le_of_le hLK) := by
    have hmem :=
      D.frobeniusCorrectionTerms_mem_infiniteUnitAddSubgroup
        A v K L hLK phi sigma1 sigma2 pi1 pi3 pi4 hpi1 hpi3 hpi4
    change ∀ i : Fin 3,
      (![p4 - p3, p1 - p3,
          p3 - D.frobeniusQuotientAction A KR.field L hLK tau1 p3] :
        Fin 3 → ambientFixedAddSubgroup A E) i ∈
          v.infiniteUnitAddSubgroup E K
            (D.maximalUnramifiedField_le_of_le hLK)
    change ∀ i : Fin 3,
      (![p4 - p3, p1 - p3,
          p3 - D.frobeniusQuotientAction A KR.field L hLK tau1 p3] :
        Fin 3 → ambientFixedAddSubgroup A E) i ∈
          v.infiniteUnitAddSubgroup E K
            (D.maximalUnramifiedField_le_of_le hLK) at hmem
    exact hmem
  have huMem : u ∈ v.infiniteUnitAddSubgroup E K
      (D.maximalUnramifiedField_le_of_le hLK) := by
    simpa [u, p1, p3, p4, E, S1, S3, S4, sigma3, sigma4, m,
      pi1, pi3] using
      D.frobeniusPowerSum_alternating_mem_infiniteUnitAddSubgroup
        A v K L hLK phi sigma1 sigma2 pi1 pi3 pi4 hpi1 hpi3 hpi4
  have hactionMem :=
    D.frobeniusMultiplicativityCorrectionAction_mem_degreeKernel
      KR L hLK phi sigma1 sigma2 hphi
  let tau : Fin 3 →
      (D.extensionNormalizedDegreeContinuous KR L hLK).toMonoidHom.ker :=
    fun i ↦ ⟨frobeniusMultiplicativityCorrectionAction tau1 tau4 i, by
      simpa [tau1, tau4, sigma4, m] using hactionMem i⟩
  let uU : v.infiniteUnitAddSubgroup E K
      (D.maximalUnramifiedField_le_of_le hLK) := ⟨u, huMem⟩
  let uiU : Fin 3 → v.infiniteUnitAddSubgroup E K
      (D.maximalUnramifiedField_le_of_le hLK) :=
    fun i ↦ ⟨correction i, hcorrectionMem i⟩
  have hraw := D.frobeniusPowerSum_mul_action_sub A KR L hLK
    phi sigma1 sigma2 pi1 pi3 pi4
  have hdiff :=
    frobeniusMultiplicativity_actionDifference_eq_correctionSum
      B tau1 tau4 p1 p3 p4
  change
      (D.frobeniusQuotientAction A KR.field L hLK tau4 p4 - p4) +
          (D.frobeniusQuotientAction A KR.field L hLK tau1 p1 - p1) +
        (p3 - D.frobeniusQuotientAction A KR.field L hLK (tau4 * tau1) p3) =
      ∑ i : Fin 3,
        (D.frobeniusQuotientAction A KR.field L hLK
            (frobeniusMultiplicativityCorrectionAction tau1 tau4 i)
            (correction i) - correction i) at hdiff
  have hstar :
      D.frobeniusQuotientAction A KR.field L hLK phi.1 uU.1 - uU.1 =
        ∑ i ∈ (Finset.univ : Finset (Fin 3)),
          (D.frobeniusQuotientAction A KR.field L hLK (tau i).1 (uiU i).1 -
            (uiU i).1) := by
    change D.frobeniusQuotientAction A KR.field L hLK phi.1 u - u = _
    rw [show D.frobeniusQuotientAction A KR.field L hLK phi.1 u - u =
      (D.frobeniusQuotientAction A KR.field L hLK tau4 p4 - p4) +
      (D.frobeniusQuotientAction A KR.field L hLK tau1 p1 - p1) +
      (p3 - D.frobeniusQuotientAction A KR.field L hLK (tau4 * tau1) p3) by
        simpa [u, p1, p3, p4, tau1, tau4, sigma3, sigma4, m,
          E, S1, S3, S4, pi1, pi3] using hraw]
    simpa only [tau, uiU, correction, B,
      D.frobeniusQuotientRepresentation_apply] using hdiff
  let hIfinite : Finite
      (I.toSubgroup ⧸ extensionSubgroup I E hEI) :=
    D.maximalUnramifiedExtension_finite KR.field L hLK
  obtain ⟨aK, haKdescend, haKunitNorm⟩ :=
    v.universalNormDescent hAxiom K L hLK phi hphi
      (Finset.univ : Finset (Fin 3)) tau uU uiU hstar
  have haKnormRaw : aK.1 ∈ infiniteNormSubgroup A E K.field :=
    v.infiniteUnitNormSubgroup_le_normSubgroup E K haKunitNorm
  let r1 := relativeNorm A K.field S1 hS1K pi1
  let r2 := relativeNorm A K.field S2 hS2K pi2
  let r3 := relativeNorm A K.field S3 hS3K pi3
  let r4 := relativeNorm A K.field S4 hS4K pi4
  have hnormu := D.relativeNorm_frobeniusPowerSum_alternating A KR L hLK
    phi sigma1 sigma2 hphi pi1 pi3 pi4
  have hclasses41 :
      D.maximalUnramifiedNormClass A K.field L r4 +
        D.maximalUnramifiedNormClass A K.field L r1 =
          D.maximalUnramifiedNormClass A K.field L r3 := by
    apply D.maximalUnramifiedNormClass_add_eq_of_relativeNorm A KR L hLK
      r4 r1 r3 u hnormu
    refine ⟨aK.1, haKdescend, ?_⟩
    exact (D.mem_maximalUnramifiedNormSubgroup_iff A K.field L aK.1).2 (by
      simpa only [E] using haKnormRaw)
  have hclasses12 :
      D.maximalUnramifiedNormClass A K.field L r1 +
        D.maximalUnramifiedNormClass A K.field L r2 =
          D.maximalUnramifiedNormClass A K.field L r3 := by
    have hr42 : r4 = r2 := by
      simpa [r4, r2, S4, S2, sigma4, m] using hnorm42
    rw [← hr42, add_comm]
    exact hclasses41
  apply D.reciprocityMap_mul_of_primeNormClass_eq
    A v hAxiom K L hLK sigma1 sigma2 pi1 pi2 pi3
      hpi1 hpi2 hpi3
  simpa [r1, r2, r3, E, S1, S2, S3, sigma3, pi1, pi2, pi3]
    using hclasses12

end DegreeData
end reciprocityMapMultiplicativity

end

end ClassFormation

end
