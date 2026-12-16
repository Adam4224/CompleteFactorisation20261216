-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import DZ436.P0101
public import DZ436.P0209
public import DZ436.P0027
public import DZ436.P0122
public import DZ436.P0205
public import DZ436.P0215
public import DZ436.P0181
public import DZ436.P0212
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import DZ436.P0096
public import DZ436.P0093
public import DZ436.P0204
public import DZ436.P0083
public import DZ436.P0087
public import DZ436.P0058
public import DZ436.P0059
public import Mathlib.FieldTheory.Galois.GaloisClosure
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import DZ436.P0195
public import DZ436.P0053
public import DZ436.P0119
public import DZ436.P0144
public import DZ436.P0131
public import DZ436.P0220
public import DZ436.P0099
public import DZ436.P0062
public import DZ436.P0112
public import DZ436.P0105
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.Basic
public import DZ436.P0130
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.IdealMap
public import DZ436.P0111
public import ClassFieldTheory.AlgebraicNumberTheory.Idele.PrincipalCore
public import DZ436.P0116
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import DZ436.P0221
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Data.Multiset.Count
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.QuadraticReciprocity
section






/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/



set_option autoImplicit false

/-!
# Gauss reciprocity and its supplementary laws

This file proves Gauss reciprocity and its supplementary laws. Mathlib's Jacobi symbol has a natural-number
denominator, so an integer denominator `b` is written canonically as
`jacobiSym a b.natAbs`, as is forced by the principal ideal `(b)`.
-/

open scoped NumberTheorySymbols

namespace AlgebraicNumberTheory
namespace PowerResidueSymbols

/-- Positive form of Gauss reciprocity for arbitrary coprime odd natural
numbers (not only primes). -/
theorem gaussReciprocity_nat
    {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a.Coprime b) :
    J((a : ℤ) | b) * J((b : ℤ) | a) =
      (-1 : ℤ) ^ (a / 2 * (b / 2)) := by
  rw [jacobiSym.quadratic_reciprocity ha hb, mul_assoc]
  have hsq : J((b : ℤ) | a) ^ 2 = 1 := by
    apply jacobiSym.sq_one
    simpa [Int.gcd_eq_natAbs] using hab.symm.gcd_eq_one
  rw [← pow_two, hsq, mul_one]

/-- **Gauss reciprocity.**  This signed formulation
applies to all odd, relatively prime integers. -/
theorem gaussReciprocity
    {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (hab : a.natAbs.Coprime b.natAbs) :
    J(a | b.natAbs) * J(b | a.natAbs) =
      (-1 : ℤ) ^
        (a.natAbs / 2 * (b.natAbs / 2) +
          (if a < 0 then b.natAbs / 2 else 0) +
          (if b < 0 then a.natAbs / 2 else 0)) := by
  have ha' : Odd a.natAbs := ha.natAbs
  have hb' : Odd b.natAbs := hb.natAbs
  have hpos :=
    gaussReciprocity_nat ha' hb' hab
  have hchiA :
      ZMod.χ₄ a.natAbs = (-1 : ℤ) ^ (a.natAbs / 2) :=
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha')
  have hchiB :
      ZMod.χ₄ b.natAbs = (-1 : ℤ) ^ (b.natAbs / 2) :=
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hb')
  by_cases hna : a < 0
  · have ha_cast : a = -(a.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_neg hna, neg_neg]
    by_cases hnb : b < 0
    · have hb_cast : b = -(b.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_neg hnb, neg_neg]
      rw [ite_eq_left hna, ite_eq_left hnb]
      rw [ha_cast, hb_cast]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [jacobiSym.neg _ hb', jacobiSym.neg _ ha', hchiA, hchiB]
      calc
        ((-1 : ℤ) ^ (b.natAbs / 2) *
              J((a.natAbs : ℤ) | b.natAbs)) *
            ((-1 : ℤ) ^ (a.natAbs / 2) *
              J((b.natAbs : ℤ) | a.natAbs)) =
            ((-1 : ℤ) ^ (a.natAbs / 2 * (b.natAbs / 2))) *
              ((-1 : ℤ) ^ (b.natAbs / 2)) *
              ((-1 : ℤ) ^ (a.natAbs / 2)) := by
                rw [← hpos]
                ring
        _ = (-1 : ℤ) ^
              (a.natAbs / 2 * (b.natAbs / 2) +
                b.natAbs / 2 + a.natAbs / 2) := by
              rw [pow_add, pow_add]
    · have hb_nonneg : 0 ≤ b := le_of_not_gt hnb
      have hb_cast : (b.natAbs : ℤ) = b :=
        Int.natAbs_of_nonneg hb_nonneg
      rw [ite_eq_left hna, ite_eq_right hnb]
      rw [ha_cast, ← hb_cast]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [jacobiSym.neg _ hb', hchiB]
      calc
        ((-1 : ℤ) ^ (b.natAbs / 2) *
              J((a.natAbs : ℤ) | b.natAbs)) *
            J((b.natAbs : ℤ) | a.natAbs) =
            ((-1 : ℤ) ^ (b.natAbs / 2)) *
              ((-1 : ℤ) ^
                (a.natAbs / 2 * (b.natAbs / 2))) := by
              rw [mul_assoc, hpos]
        _ = (-1 : ℤ) ^
              (a.natAbs / 2 * (b.natAbs / 2) +
                b.natAbs / 2 + 0) := by
              rw [add_zero, pow_add, mul_comm]
  · have ha_nonneg : 0 ≤ a := le_of_not_gt hna
    have ha_cast : (a.natAbs : ℤ) = a :=
      Int.natAbs_of_nonneg ha_nonneg
    by_cases hnb : b < 0
    · have hb_cast : b = -(b.natAbs : ℤ) := by
        rw [Int.natCast_natAbs, abs_of_neg hnb, neg_neg]
      rw [ite_eq_right hna, ite_eq_left hnb]
      rw [← ha_cast, hb_cast]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      rw [jacobiSym.neg _ ha', hchiA]
      calc
        J((a.natAbs : ℤ) | b.natAbs) *
            ((-1 : ℤ) ^ (a.natAbs / 2) *
              J((b.natAbs : ℤ) | a.natAbs)) =
            ((-1 : ℤ) ^
                (a.natAbs / 2 * (b.natAbs / 2))) *
              ((-1 : ℤ) ^ (a.natAbs / 2)) := by
              rw [← hpos]
              ring
        _ = (-1 : ℤ) ^
              (a.natAbs / 2 * (b.natAbs / 2) + 0 +
                a.natAbs / 2) := by
              rw [add_zero, pow_add]
    · have hb_nonneg : 0 ≤ b := le_of_not_gt hnb
      have hb_cast : (b.natAbs : ℤ) = b :=
        Int.natAbs_of_nonneg hb_nonneg
      rw [ite_eq_right hna, ite_eq_right hnb]
      rw [← ha_cast, ← hb_cast]
      simp only [Int.natAbs_natCast, add_zero]
      exact hpos

/-- The first supplementary law, expressed by its parity exponent. -/
theorem gaussSupplement_neg_one
    {b : ℕ} (hb : Odd b) :
    J((-1 : ℤ) | b) = (-1 : ℤ) ^ ((b - 1) / 2) := by
  rw [jacobiSym.at_neg_one hb,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hb)]
  congr 1
  obtain ⟨k, rfl⟩ := hb
  omega

/-- The second supplementary law in residue-class form. -/
theorem gaussSupplement_two
    {b : ℕ} (hb : Odd b) :
    J((2 : ℤ) | b) =
      if b % 8 = 1 ∨ b % 8 = 7 then 1 else -1 := by
  have hbne : b % 2 ≠ 0 := by
    rw [Nat.odd_iff.mp hb]
    decide
  rw [jacobiSym.at_two hb, ZMod.χ₈_nat_eq_if_mod_eight,
    ite_eq_right hbne]

/-- For odd `b`, the mod-eight sign is the classical exponent
`(-1)^((b²-1)/8)`. -/
theorem twoSupplementSign_eq_neg_one_pow
    {b : ℕ} (hb : Odd b) :
    (if b % 8 = 1 ∨ b % 8 = 7 then (1 : ℤ) else -1) =
      (-1 : ℤ) ^ ((b ^ 2 - 1) / 8) := by
  have hbmod : b % 2 = 1 := Nat.odd_iff.mp hb
  have hresidue :
      b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by
    have hlt : b % 8 < 8 := Nat.mod_lt b (by decide)
    have hparity : (b % 8) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd b (by decide : 2 ∣ 8)]
      exact hbmod
    omega
  rcases hresidue with h1 | h3 | h5 | h7
  · let q := b / 8
    have hbq : b = 8 * q + 1 := by
      dsimp [q]
      have hdiv := Nat.mod_add_div b 8
      omega
    have hsquare :
        (8 * q + 1) ^ 2 =
          8 * (8 * q ^ 2 + 2 * q) + 1 := by
      ring
    have hexponent :
        (b ^ 2 - 1) / 8 = 8 * q ^ 2 + 2 * q := by
      rw [hbq, hsquare, Nat.add_sub_cancel, Nat.mul_div_right]
      decide
    have heven : Even (8 * q ^ 2 + 2 * q) := by
      refine ⟨4 * q ^ 2 + q, ?_⟩
      ring
    rw [ite_eq_left (Or.inl h1), hexponent, heven.neg_one_pow]
  · let q := b / 8
    have hbq : b = 8 * q + 3 := by
      dsimp [q]
      have hdiv := Nat.mod_add_div b 8
      omega
    have hsquare :
        (8 * q + 3) ^ 2 =
          8 * (8 * q ^ 2 + 6 * q + 1) + 1 := by
      ring
    have hexponent :
        (b ^ 2 - 1) / 8 = 8 * q ^ 2 + 6 * q + 1 := by
      rw [hbq, hsquare, Nat.add_sub_cancel, Nat.mul_div_right]
      decide
    have hodd : Odd (8 * q ^ 2 + 6 * q + 1) := by
      refine ⟨4 * q ^ 2 + 3 * q, ?_⟩
      ring
    rw [ite_eq_right, hexponent, hodd.neg_one_pow]
    omega
  · let q := b / 8
    have hbq : b = 8 * q + 5 := by
      dsimp [q]
      have hdiv := Nat.mod_add_div b 8
      omega
    have hsquare :
        (8 * q + 5) ^ 2 =
          8 * (8 * q ^ 2 + 10 * q + 3) + 1 := by
      ring
    have hexponent :
        (b ^ 2 - 1) / 8 = 8 * q ^ 2 + 10 * q + 3 := by
      rw [hbq, hsquare, Nat.add_sub_cancel, Nat.mul_div_right]
      decide
    have hodd : Odd (8 * q ^ 2 + 10 * q + 3) := by
      refine ⟨4 * q ^ 2 + 5 * q + 1, ?_⟩
      ring
    rw [ite_eq_right, hexponent, hodd.neg_one_pow]
    omega
  · let q := b / 8
    have hbq : b = 8 * q + 7 := by
      dsimp [q]
      have hdiv := Nat.mod_add_div b 8
      omega
    have hsquare :
        (8 * q + 7) ^ 2 =
          8 * (8 * q ^ 2 + 14 * q + 6) + 1 := by
      ring
    have hexponent :
        (b ^ 2 - 1) / 8 = 8 * q ^ 2 + 14 * q + 6 := by
      rw [hbq, hsquare, Nat.add_sub_cancel, Nat.mul_div_right]
      decide
    have heven : Even (8 * q ^ 2 + 14 * q + 6) := by
      refine ⟨4 * q ^ 2 + 7 * q + 3, ?_⟩
      ring
    rw [ite_eq_left (Or.inr h7), hexponent, heven.neg_one_pow]

/-- The second supplementary law, expressed by its parity exponent. -/
theorem gaussSupplement_two_pow
    {b : ℕ} (hb : Odd b) :
    J((2 : ℤ) | b) = (-1 : ℤ) ^ ((b ^ 2 - 1) / 8) := by
  rw [gaussSupplement_two hb, twoSupplementSign_eq_neg_one_pow hb]

end PowerResidueSymbols
end AlgebraicNumberTheory

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.RamificationIndex
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# Ramification index and finite-place completion

The ideal-theoretic ramification index at the centre of a finite-place
extension agrees with the ramification index of the corresponding explicit
localized completions.  The comparison uses a global integral uniformizer:
its valuation in the completed target is the global ramification index, and
its image generates the completed base maximal ideal.
-/

open scoped NumberField Classical NNReal ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory
open LocalFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField

variable
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

/-- The ramification index of the maximal ideals in the explicit localized
completions is the ramification index of the corresponding global ideals. -/
theorem chosenFinitePlace_completed_ramificationIdx'_eq_centre
    (v : HeightOneSpectrum (𝓞 K)) :
    (𝓂[ChosenFinitePlaceBaseCompletion (K := K) v] :
        Ideal 𝒪[ChosenFinitePlaceBaseCompletion (K := K) v]).ramificationIdx'
      (𝓂[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v] :
        Ideal 𝒪[ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v]) =
      v.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
  let vK := HeightOneSpectrum.adicAbv K v
  let w := chosenFinitePlaceExtension (L := L) v
  let W := finitePlaceExtensionCentre (K := K) (L := L) v w
  let : W.asIdeal.LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver (K := K) (L := L) v w
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let πData := chosenFinitePlaceCompletionIntegralUniformizer v
  let πBase : 𝒪[vK.Completion] := πData.completionInteger
  let integerMap : 𝒪[vK.Completion] →+* 𝒪[E] :=
    algebraMap 𝒪[vK.Completion] 𝒪[E]
  let πTarget : 𝒪[E] :=
    integerMap πBase
  let eTarget : 𝒪[E] ≃+* W.adicCompletionIntegers L :=
    chosenFinitePlaceLocalizedIntegerRingEquiv (K := K) (L := L) v
  let eGlobal : ℕ := v.asIdeal.ramificationIdx' W.asIdeal
  have hπTargetField :
      (eTarget πTarget : W.adicCompletion L) =
        algebraMap L (W.adicCompletion L)
          (algebraMap K L (πData.integer : K)) := by
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (localizedCompletionEquivCompletion
              vK (RayClass.adicAbv_isNontrivial v) w
              (algebraMap vK.Completion E
                (πData.completionInteger : vK.Completion))) =
        _
    rw [(localizedCompletionEquivCompletion
      vK (RayClass.adicAbv_isNontrivial v) w).commutes,
      πData.coe_completionInteger]
    change
      finitePlaceExtensionAdicCompletionRingEquiv
            (K := K) (L := L) v w
            (AbsoluteValue.completionMap
              vK w.1 w.2
              (algebraMap K vK.Completion
                (πData.integer : K))) =
        _
    rw [AbsoluteValue.completionMap_coe,
      finitePlaceExtensionAdicCompletionRingEquiv_toCompletion]
    rfl
  have hπTargetValuation :
      Valued.v (eTarget πTarget : W.adicCompletion L) =
        WithZero.exp (-(eGlobal : ℤ)) := by
    rw [hπTargetField]
    calc
      Valued.v
          (algebraMap L (W.adicCompletion L)
            (algebraMap K L (πData.integer : K))) =
          W.valuation L (algebraMap K L (πData.integer : K)) :=
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation'
          W (algebraMap K L (πData.integer : K))
      _ = (v.valuation K (πData.integer : K)) ^ eGlobal := by
        dsimp only [eGlobal]
        rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal W.asIdeal v.ne_bot]
        symm
        exact HeightOneSpectrum.valuation_liesOver
          L v W (πData.integer : K)
      _ = WithZero.exp (-1 : ℤ) ^ eGlobal := by
        rw [HeightOneSpectrum.valuation_of_algebraMap,
          πData.intValuation_eq_exp_neg_one]
      _ = WithZero.exp (eGlobal • (-1 : ℤ)) :=
        (WithZero.exp_nsmul _ _).symm
      _ = WithZero.exp (-(eGlobal : ℤ)) := by
        congr 1
        simp only [nsmul_eq_mul, mul_neg, mul_one]
  let targetDVF :
      ValuationTheory.DiscreteValuationField.DVF
        (W.adicCompletion L) :=
    { ValueGroup := WithZero (Multiplicative ℤ)
      valuation := Valued.v }
  let concreteRingEquiv :
      targetDVF.valuationSubring ≃+* W.adicCompletionIntegers L :=
    RingEquiv.subringCongr
      (show targetDVF.valuation.valuationSubring.toSubring =
        (W.adicCompletionIntegers L).toSubring by rfl)
  let πConcrete : targetDVF.valuationSubring :=
    concreteRingEquiv.symm (eTarget πTarget)
  obtain ⟨ϖ, hϖ⟩ := targetDVF.exists_uniformizer
  have hϖValuation :
      Valued.v (ϖ : W.adicCompletion L) =
        WithZero.exp (-1 : ℤ) := by
    have h := hϖ
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (W.valuedAdicCompletion_surjective L)] at h
    exact h
  have hπConcreteMem (n : ℕ) :
      πConcrete ∈ targetDVF.maximalIdeal ^ n ↔ n ≤ eGlobal := by
    rw [ValuationTheory.DiscreteValuationField.Valuation.mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
      targetDVF.valuation hϖ n]
    change Valued.v (πConcrete : W.adicCompletion L) ≤
      Valued.v ((ϖ : W.adicCompletion L) ^ n) ↔ n ≤ eGlobal
    have hCoe :
        (πConcrete : W.adicCompletion L) =
          (eTarget πTarget : W.adicCompletion L) := rfl
    rw [hCoe]
    rw [hπTargetValuation, map_pow, hϖValuation]
    rw [← WithZero.exp_nsmul]
    simp only [nsmul_eq_mul, mul_neg, mul_one]
    rw [WithZero.exp_le_exp]
    omega
  have hπTargetConcreteMem (n : ℕ) :
      eTarget πTarget ∈
          (IsLocalRing.maximalIdeal
            (W.adicCompletionIntegers L)) ^ n ↔
        n ≤ eGlobal := by
    have htransport :=
      ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
        concreteRingEquiv n πConcrete
    rw [concreteRingEquiv.apply_symm_apply] at htransport
    exact htransport.trans (hπConcreteMem n)
  have hπTargetMem (n : ℕ) :
      πTarget ∈ (𝓂[E] : Ideal 𝒪[E]) ^ n ↔ n ≤ eGlobal :=
    (ValuationTheory.ringEquiv_mem_maximalIdeal_pow_iff
      eTarget n πTarget).symm.trans (hπTargetConcreteMem n)
  let baseDVF :
      ValuationTheory.DiscreteValuationField.DVF vK.Completion :=
    { ValueGroup := ValuativeRel.ValueGroupWithZero vK.Completion
      valuation := ValuativeRel.valuation vK.Completion }
  have hπBaseGenerates :
      (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]) =
        Ideal.span ({πBase} : Set 𝒪[vK.Completion]) :=
    baseDVF.maximalIdeal_eq_span_uniformizer
      πData.completionInteger_isUniformizer
  change
    (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]).ramificationIdx'
      (𝓂[E] : Ideal 𝒪[E]) = eGlobal
  apply Ideal.ramificationIdx'_spec
  · calc
      Ideal.map integerMap
          (𝓂[vK.Completion] : Ideal 𝒪[vK.Completion]) =
          Ideal.map integerMap
            (Ideal.span ({πBase} : Set 𝒪[vK.Completion])) :=
        congrArg (Ideal.map integerMap) hπBaseGenerates
      _ ≤ (𝓂[E] : Ideal 𝒪[E]) ^ eGlobal := by
        apply Ideal.map_le_iff_le_comap.mpr
        rw [Ideal.span_le]
        intro x hx
        have hxπ : x = πBase := Set.mem_singleton_iff.mp hx
        subst x
        change πTarget ∈ (𝓂[E] : Ideal 𝒪[E]) ^ eGlobal
        exact (hπTargetMem eGlobal).2 le_rfl
  · intro hdeep
    have hπDeep : πTarget ∈ (𝓂[E] : Ideal 𝒪[E]) ^ (eGlobal + 1) :=
      hdeep (Ideal.mem_map_of_mem
        integerMap
        πData.completionInteger_mem_maximalIdeal)
    exact (Nat.not_succ_le_self eGlobal)
      ((hπTargetMem (eGlobal + 1)).1 hπDeep)

/-- The ramification index computed using the integral-closure valuation
chosen for the finite local extension equals the ideal-theoretic index at
the corresponding global centre. -/
theorem chosenFinitePlace_chosenLocal_ramificationIndex_eq_centre
    (v : HeightOneSpectrum (𝓞 K)) :
    let C := ChosenFinitePlaceBaseCompletion (K := K) v;
    let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v;
    letI : FiniteDimensional C E :=
      chosenFinitePlaceLocalizedFiniteDimensional (K := K) (L := L) v;
    letI : Algebra.IsSeparable C E :=
      (chosenFinitePlaceLocalizedIsGalois
        (K := K) (L := L) v).to_isSeparable;
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
      (localCompleteDVF C).toDVF
      (chosenLocalExtensionCompleteDVF C E).toDVF =
      v.asIdeal.ramificationIdx'
        (finitePlaceExtensionCentre
          (K := K) (L := L) v
          (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
  dsimp only
  let C := ChosenFinitePlaceBaseCompletion (K := K) v
  let E := ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let : FiniteDimensional C E :=
    chosenFinitePlaceLocalizedFiniteDimensional (K := K) (L := L) v
  let : Algebra.IsSeparable C E :=
    (chosenFinitePlaceLocalizedIsGalois
      (K := K) (L := L) v).to_isSeparable
  let base := localCompleteDVF C
  let target := chosenLocalExtensionCompleteDVF C E
  let V := base.valuation.valuationSubring
  let : HenselianRing V (IsLocalRing.maximalIdeal V) :=
    ValuationTheory.DiscreteValuationField.Valuation.henselianRing
      base.valuation
  let : base.valuation.HasExtension target.valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension C E
  let : base.valuation.HasExtension (ValuativeRel.valuation E) :=
    chosenFinitePlaceLocalizedValuationHasExtension
      (K := K) (L := L) v
  let : V.valuation.HasExtension target.valuation :=
    ⟨(Valuation.isEquiv_valuation_valuationSubring
      base.valuation).symm.trans
        (Valuation.HasExtension.val_isEquiv_comap
          (vR := base.valuation) (vA := target.valuation))⟩
  let : V.valuation.HasExtension (ValuativeRel.valuation E) :=
    ⟨(Valuation.isEquiv_valuation_valuationSubring
      base.valuation).symm.trans
        (Valuation.HasExtension.val_isEquiv_comap
          (vR := base.valuation) (vA := ValuativeRel.valuation E))⟩
  have hRing :
      target.valuation.valuationSubring =
        (ValuativeRel.valuation E).valuationSubring :=
    ValuationTheory.Henselian.valuationSubring_eq_of_henselianRing
      V target.valuation (ValuativeRel.valuation E)
  let intrinsic := (ValuativeRel.valuation E).valuationSubring
  let : Algebra base.valuationSubring intrinsic :=
    Valuation.HasExtension.instAlgebra_valuationSubring
      base.valuation (ValuativeRel.valuation E)
  let eTarget : target.valuationSubring ≃+* intrinsic :=
    RingEquiv.subringCongr
      (congrArg ValuationSubring.toSubring hRing)
  let eAlg : target.valuationSubring ≃ₐ[base.valuationSubring] intrinsic :=
    AlgEquiv.ofRingEquiv (f := eTarget) (by
      intro a
      apply Subtype.ext
      rfl)
  have htransport :=
    Ideal.ramificationIdx'_map_eq
      (base.maximalIdeal) (target.maximalIdeal) eAlg
  have hMax :
      Ideal.map eTarget target.maximalIdeal =
        IsLocalRing.maximalIdeal intrinsic :=
    ValuationTheory.ringEquiv_map_maximalIdeal eTarget
  change
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
      base.toDVF target.toDVF = _
  calc
    ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
        base.toDVF target.toDVF =
        Ideal.ramificationIdx' base.maximalIdeal target.maximalIdeal := rfl
    _ = Ideal.ramificationIdx' base.maximalIdeal
          (Ideal.map eTarget target.maximalIdeal) := htransport.symm
    _ = Ideal.ramificationIdx' base.maximalIdeal
          (IsLocalRing.maximalIdeal intrinsic) := by rw [hMax]
    _ = v.asIdeal.ramificationIdx'
          (finitePlaceExtensionCentre
            (K := K) (L := L) v
            (chosenFinitePlaceExtension (L := L) v)).asIdeal := by
      change
        (𝓂[C] : Ideal 𝒪[C]).ramificationIdx'
          (𝓂[E] : Ideal 𝒪[E]) = _
      exact chosenFinitePlace_completed_ramificationIdx'_eq_centre
        (K := K) (L := L) v

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.UnramifiedComparison.All
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-! # Unramified comparisons between completions and prime ideals -/

end

-- Begin source: ClassFieldTheory.Theorems.ConductorsAndRayClassFields.AbelianConductorTameCriterion
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# Tame finite conductor exponents

For a finite abelian number-field extension, the conductor exponent at a
finite place is at most one exactly when the residue characteristic does not
divide the ideal-theoretic ramification index at any place above it.
-/

open scoped NumberField ValuativeRel
open NumberField IsDedekindDomain

noncomputable section

namespace ClassFieldTheory

/-- At any prime above `v`, the finite conductor exponent is at most one
exactly when the residue characteristic is prime to the ramification index.
The criterion is independent of the chosen prime above `v`. -/
theorem IsAbelianConductor.finiteExponent_le_one_iff_residueChar_not_dvd_ramificationIdx
    {K L : Type}
    [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {c : RayClassModulus K}
    (hc : IsAbelianConductor K L c)
    (v : HeightOneSpectrum (𝓞 K))
    (W : HeightOneSpectrum (𝓞 L))
    (hW : W.asIdeal.LiesOver v.asIdeal) :
    c.finitePart v ≤ 1 ↔
      ¬ ringChar (𝓞 K ⧸ v.asIdeal) ∣
        W.asIdeal.ramificationIdx (𝓞 K) := by
  let p : ℕ := ringChar (𝓞 K ⧸ v.asIdeal)
  let : Finite (𝓞 K ⧸ v.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let : Fact p.Prime :=
    ⟨CharP.prime_ringChar (𝓞 K ⧸ v.asIdeal)⟩
  let : CharP (𝓞 K ⧸ v.asIdeal) p :=
    ringChar.charP (R := 𝓞 K ⧸ v.asIdeal)
  let C := _root_.ChosenFinitePlaceBaseCompletion (K := K) v
  let E := _root_.ChosenFinitePlaceLocalizedCompletion (K := K) (L := L) v
  let : FiniteDimensional C E :=
    _root_.chosenFinitePlaceLocalizedFiniteDimensional
      (K := K) (L := L) v
  let : Algebra.IsSeparable C E :=
    (_root_.chosenFinitePlaceLocalizedIsGalois
      (K := K) (L := L) v).to_isSeparable
  let vK := HeightOneSpectrum.adicAbv K v
  let w := _root_.chosenFinitePlaceExtension (L := L) v
  let : IsAbelianGalois C E :=
    LocalClassFieldTheory.localizedCompletion_isAbelianGalois
      vK (RayClass.adicAbv_isNontrivial v) w
  let base := (LocalFieldTheory.localCompleteDVF C).toDVF
  let target :=
    (LocalFieldTheory.chosenLocalExtensionCompleteDVF C E).toDVF
  have hp_ne : p ≠ 0 :=
    (Fact.out : p.Prime).ne_zero
  let eBase := _root_.finitePlaceIdealResidueEquivCompletion v
  let : CharP base.residueField p := by
    change CharP (IsLocalRing.ResidueField 𝒪[C]) p
    exact CharP.of_ringHom_of_ne_zero eBase.toRingHom p hp_ne
  let : CharP target.residueField p :=
    CharP.of_ringHom_of_ne_zero
      (ValuationTheory.DiscreteValuationField.ValuedExtension.residueMap
        base target) p hp_ne
  have hLocal :
      LocalClassFieldTheory.localConductorExponent C E ≤ 1 ↔
        ¬ p ∣
          ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
            base target := by
    exact
      LocalClassFieldTheory.localConductorExponent_le_one_iff_residueChar_not_dvd_ramificationIndex
        C E p
  let H :=
    GlobalClassFieldTheory.GlobalClassFields.ideleClassNormConductorialSubgroup
      (K := K) (L := L)
  let d : RayClassModulus K :=
    { finitePart := H.fullConductor.finitePart
      infinitePart := H.fullConductor.infinitePart }
  have hd : IsAbelianConductor K L d :=
    normFullConductor_isAbelianConductor K L
  have hcd : c = d := by
    apply le_antisymm
    · exact (hc d).mp ((hd d).mpr le_rfl)
    · exact (hd c).mp ((hc c).mpr le_rfl)
  have hCoeff :
      c.finitePart v =
        GlobalClassFieldTheory.GlobalClassFields.ideleClassNormChosenFinitePlaceLocalConductorExponent
          (K := K) (L := L) v := by
    rw [hcd]
    simpa only [d] using
      (abelianFullConductor_finiteExponent_eq_localConductorExponent
        (K := K) (L := L) v)
  have hChosen :
      GlobalClassFieldTheory.GlobalClassFields.ideleClassNormChosenFinitePlaceLocalConductorExponent
          (K := K) (L := L) v =
        LocalClassFieldTheory.localConductorExponent C E := by
    rfl
  let P := v.asIdeal
  let Q := W.asIdeal
  let Qc :=
    (_root_.finitePlaceExtensionCentre
      (K := K) (L := L) v w).asIdeal
  let : Q.LiesOver P := hW
  let : Qc.LiesOver P :=
    _root_.finitePlaceExtensionCentre_liesOver
      (K := K) (L := L) v w
  let G := L ≃ₐ[K] L
  let : Finite G := IsGaloisGroup.finite G K L
  let : IsGaloisGroup G (𝓞 K) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing G (𝓞 K) (𝓞 L) K L
  have hIdxLocal :
      ValuationTheory.DiscreteValuationField.ValuedExtension.ramificationIndex
          base target = P.ramificationIdx' Qc := by
    exact _root_.chosenFinitePlace_chosenLocal_ramificationIndex_eq_centre
      (K := K) (L := L) v
  have hIdxOldNew : P.ramificationIdx' Qc =
      Qc.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx'_eq_ramificationIdx P Qc v.ne_bot
  have hIdxConjugate : Qc.ramificationIdx (𝓞 K) =
      Q.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_eq_of_isGaloisGroup P Qc Q G
  rw [hCoeff, hChosen, hLocal, hIdxLocal, hIdxOldNew,
    hIdxConjugate]

end ClassFieldTheory

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Completion.All
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false

/-! # Completions of number fields and their local comparisons -/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.IntegralTensorSupport.All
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
# Integral support for relative adelic tensor products

Public aggregate for the lattice, localization, local tensor decomposition,
and finite-support results controlling integral relative ideles.
-/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Adele.All
section














/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/











set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-! # Adelic coordinates and restricted products -/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.UnboundedDegree
section












/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/









set_option autoImplicit false

/-!
# Unbounded finite Galois degrees inside an infinite Galois extension

A finite-dimensional extension has only finitely many automorphisms. An
infinite Galois group therefore supplies arbitrarily large linearly
independent finite families. Their finite Galois closures give the required
actual intermediate fields.
-/

namespace AlgebraicNumberTheory

universe u v

/-- An extension with infinitely many base-field automorphisms contains
finite Galois intermediate fields of arbitrarily large degree. -/
theorem exists_finiteGaloisIntermediateField_finrank_ge_of_infinite_aut
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [Infinite (L ≃ₐ[K] L)] (N : ℕ) :
    ∃ M : FiniteGaloisIntermediateField K L, N ≤ Module.finrank K M := by
  classical
  have hRank : Cardinal.aleph0 ≤ Module.rank K L := by
    apply le_of_not_gt
    intro h
    let : Module.Finite K L := Module.rank_lt_aleph0_iff.mp h
    exact not_finite (L ≃ₐ[K] L)
  have hN : (N : Cardinal) ≤ Module.rank K L :=
    Cardinal.natCast_lt_aleph0.le.trans hRank
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank (R := K) (M := L) hN
  let M : FiniteGaloisIntermediateField K L :=
    FiniteGaloisIntermediateField.adjoin K (Set.range f)
  have hmem : ∀ i, f i ∈ M.toIntermediateField := by
    intro i
    exact FiniteGaloisIntermediateField.subset_adjoin K (Set.range f) ⟨i, rfl⟩
  let g : Fin N → M := fun i ↦ ⟨f i, hmem i⟩
  have hg : LinearIndependent K g :=
    LinearIndependent.of_comp M.toIntermediateField.val.toLinearMap hf
  exact ⟨M, by simpa using hg.fintype_card_le_finrank⟩

/-- An infinite Galois intermediate extension contains ambient finite
Galois intermediate fields of arbitrarily large degree. The actual lift
keeps the field inclusion available to arithmetic consumers. -/
theorem exists_finiteGaloisIntermediateField_le_finrank_ge_of_infinite_aut
    (K : Type u) (Ω : Type v) [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) [IsGalois K L] [Infinite (L ≃ₐ[K] L)]
    (N : ℕ) :
    ∃ E : FiniteGaloisIntermediateField K Ω,
      E.toIntermediateField ≤ L ∧ N ≤ Module.finrank K E := by
  obtain ⟨M, hM⟩ :=
    exists_finiteGaloisIntermediateField_finrank_ge_of_infinite_aut K L N
  let e : M.toIntermediateField ≃ₐ[K]
      IntermediateField.lift M.toIntermediateField :=
    IntermediateField.liftAlgEquiv M.toIntermediateField
  let : IsGalois K M.toIntermediateField := M.isGalois
  let E : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := IntermediateField.lift M.toIntermediateField
      finiteDimensional := e.toLinearEquiv.finiteDimensional
      isGalois := IsGalois.of_algEquiv e }
  refine ⟨E, IntermediateField.lift_le M.toIntermediateField, ?_⟩
  change N ≤ Module.finrank K (IntermediateField.lift M.toIntermediateField)
  rw [← e.toLinearEquiv.finrank_eq]
  exact hM

end AlgebraicNumberTheory

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Galois.All
section
















/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/













set_option autoImplicit false

/-! # Galois subextensions and fixed-field constructions -/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.Cohomology.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-! # Cohomology of ideles and supported local decompositions -/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.Idele.All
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
# Ideles and idele classes

Public aggregate for the idele group and the idele class group of a number
field.
-/

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteUnramifiedEtaleBridge
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false
/-!
# Finite-place unramifiedness bridges for number fields

This file transports finite-place unramifiedness across an equivalence of top
fields and connects the number-theoretic predicate to the commutative-algebra
notions of formal unramifiedness and étaleness for rings of integers.
-/

open scoped NumberField

noncomputable section

universe u v w

namespace ClassFieldTower.Martinet

/-- Finite-place unramifiedness is preserved when the top number field is
replaced by an equivalent algebra over the base field. -/
theorem finitePlaceUnramifiedness_congrTop
    {K : Type u} {L : Type v} {M : Type w}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Field M] [NumberField M]
    [Algebra K L] [Algebra K M]
    (e : L ≃ₐ[K] M)
    (h : IsUnramifiedAtFinitePlaces K L) :
    IsUnramifiedAtFinitePlaces K M := by
  let hAlgebra : Algebra L M :=
    e.toRingHom.toAlgebra
  let _ := hAlgebra
  let hScalarTower : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      intro x
      exact (e.commutes x).symm)
  let _ := hScalarTower
  let eLM : L ≃ₐ[L] M :=
    AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (fun _ => rfl)
  let eOLM : (𝓞 L) ≃ₐ[𝓞 L] (𝓞 M) :=
    NumberField.RingOfIntegers.mapAlgEquiv eLM
  let hFormallyUnramified :
      Algebra.FormallyUnramified (𝓞 L) (𝓞 M) :=
    Algebra.FormallyUnramified.of_equiv eOLM
  let _ := hFormallyUnramified
  have hLM : IsUnramifiedAtFinitePlaces L M := by
    intro P
    infer_instance
  exact IsUnramifiedAtFinitePlaces.trans h hLM

/-- A formally unramified extension of rings of integers is unramified at
every finite place of the top number field. -/
theorem finitePlaceUnramifiedness_of_formallyUnramified
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    [Algebra.FormallyUnramified (𝓞 K) (𝓞 L)] :
    IsUnramifiedAtFinitePlaces K L := by
  intro P
  infer_instance

/-- An étale extension of rings of integers is unramified at every finite
place. In particular, this applies to finite étale ring-of-integers
extensions. -/
theorem finitePlaceUnramifiedness_of_etale
    {K : Type u} {L : Type v}
    [Field K] [NumberField K]
    [Field L] [NumberField L]
    [Algebra K L]
    [Algebra.Etale (𝓞 K) (𝓞 L)] :
    IsUnramifiedAtFinitePlaces K L :=
  finitePlaceUnramifiedness_of_formallyUnramified

end ClassFieldTower.Martinet

end

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.RootDiscriminantBound
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# From an integral discriminant bound to a root discriminant bound
-/

namespace AlgebraicNumberTheory.DiscriminantBounds

/-- A degree-power bound on the absolute discriminant gives a uniform
bound on the usual real root discriminant. -/
theorem rootDiscr_le_of_natAbs_discr_le_pow
    (F : Type*) [Field F] [NumberField F] (C : ℕ)
    (h : (NumberField.discr F).natAbs ≤ C ^ Module.finrank ℚ F) :
    NumberField.rootDiscr F ≤ (C : ℝ) := by
  have hn : Module.finrank ℚ F ≠ 0 := ne_of_gt Module.finrank_pos
  have hc : ((NumberField.discr F).natAbs : ℝ) ≤
      (C : ℝ) ^ Module.finrank ℚ F := by exact_mod_cast h
  have hd : |(NumberField.discr F : ℝ)| ≤
      (C : ℝ) ^ Module.finrank ℚ F := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
  rw [NumberField.rootDiscr_def, Int.cast_abs]
  calc
    |(NumberField.discr F : ℝ)| ^ (Module.finrank ℚ F : ℝ)⁻¹ ≤
        ((C : ℝ) ^ Module.finrank ℚ F) ^ (Module.finrank ℚ F : ℝ)⁻¹ :=
      Real.rpow_le_rpow (abs_nonneg _) hd (by positivity)
    _ = (C : ℝ) := Real.pow_rpow_inv_natCast (by positivity) hn

end AlgebraicNumberTheory.DiscriminantBounds

end

-- Begin source: ClassFieldTheory.AlgebraicNumberTheory.NumberField.SupportedDiscriminantBound
section













/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/










set_option autoImplicit false

/-!
# A discriminant bound from a prime-to-degree ramification support

Every prime factor of the different lies above a rational divisor of the
discriminant. The CRT trace bound controls its exponent by the exponent
in the corresponding rational prime ideal. Hence the different divides
(c), and taking the absolute ideal norm gives |disc(L)| <= c^[L:Q].
The Galois hypothesis is retained: it is what makes each e*f divide the
whole extension degree.
-/

open scoped NumberField
open NumberField UniqueFactorizationMonoid

noncomputable section

namespace AlgebraicNumberTheory.Discriminant

/-- The different divides a supported rational integer prime to the
Galois degree. -/
theorem differentIdeal_dvd_span_of_coprime_support
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (c : ℕ) (hc : 0 < c) (hcn : Nat.Coprime c (Module.finrank ℚ L))
    (hSupport : ∀ q : Nat.Primes, (q : ℤ) ∣ NumberField.discr L → (q : ℕ) ∣ c) :
    differentIdeal ℤ (𝓞 L) ∣ Ideal.span {(c : 𝓞 L)} := by
  classical
  let D : Ideal (𝓞 L) := differentIdeal ℤ (𝓞 L)
  let J : Ideal (𝓞 L) := Ideal.span {(c : 𝓞 L)}
  have hD : D ≠ 0 := differentIdeal_ne_bot
  have hJ : J ≠ 0 := by
    exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hc.ne')
  apply (dvd_iff_normalizedFactors_le_normalizedFactors hD hJ).mpr
  apply Multiset.le_iff_count.mpr
  intro P
  by_cases hPmem : P ∈ normalizedFactors D
  · have hPrime : Prime P := prime_of_normalized_factor P hPmem
    have : P.IsPrime := Ideal.isPrime_of_prime hPrime
    have : P.IsMaximal := (Ideal.isPrime_of_prime hPrime).isMaximal hPrime.ne_zero
    have hPD : P ∣ D := dvd_of_mem_normalizedFactors hPmem
    obtain ⟨q, f, hf, hqP, hq, hPNorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    have hqAbs : q ∣ (NumberField.discr L).natAbs := by
      have hN := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPD)
      rw [hPNorm, NumberField.absNorm_differentIdeal L (𝓞 L)] at hN
      exact (dvd_pow_self q hf.ne').trans hN
    have hqDiscr : (q : ℤ) ∣ NumberField.discr L :=
      Int.natAbs_dvd_natAbs.mp hqAbs
    have hqc : q ∣ c := hSupport ⟨q, hq⟩ hqDiscr
    have hqDegree : ¬ q ∣ Module.finrank ℚ L :=
      hq.coprime_iff_not_dvd.mp (hcn.of_dvd_left hqc)
    have : Fact q.Prime := ⟨hq⟩
    let p : Ideal ℤ := Ideal.span {(q : ℤ)}
    have : P.LiesOver p :=
      (Ideal.liesOver_span_iff (show P.IsPrime from inferInstance).ne_top
        (Nat.prime_iff_prime_int.mp hq)).mpr (by simpa only [map_natCast] using hqP)
    have hp0 : p ≠ ⊥ := by
      exact mt Ideal.span_singleton_eq_bot.mp (Int.natCast_ne_zero.mpr hq.ne_zero)
    have hpMap0 : p.map (algebraMap ℤ (𝓞 L)) ≠ 0 :=
      Ideal.map_ne_bot_of_ne_bot hp0
    obtain ⟨Q, _, hFactorD⟩ := Ideal.eq_prime_pow_mul_coprime hD P
    have hCount : (normalizedFactors D).count P < P.ramificationIdx ℤ := by
      apply Nat.lt_of_not_ge
      intro he
      apply ramification_power_not_dvd_differentIdeal_of_not_dvd_degree L q hq P hqDegree
      exact (pow_dvd_pow P he).trans ⟨Q, hFactorD⟩
    have hMap : p.map (algebraMap ℤ (𝓞 L)) ∣ J := by
      rw [Ideal.dvd_iff_le]
      change Ideal.span {(c : 𝓞 L)} ≤ _
      rw [Ideal.map_span, Set.image_singleton]
      apply Ideal.span_singleton_le_span_singleton.mpr
      rcases hqc with ⟨k, hk⟩
      refine ⟨(k : 𝓞 L), ?_⟩
      simp only [hk, Nat.cast_mul, map_natCast]
    have hFactors :=
      (dvd_iff_normalizedFactors_le_normalizedFactors hpMap0 hJ).mp hMap
    have hCountMap := Multiset.le_iff_count.mp hFactors P
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p P hpMap0]
      at hCountMap
    exact hCount.le.trans hCountMap
  · rw [Multiset.count_eq_zero.mpr hPmem]
    exact Nat.zero_le _

/-- A supported integer prime to a finite Galois degree bounds the root
scale of its absolute discriminant. -/
theorem natAbs_discr_le_pow_of_coprime_support
    (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (c : ℕ) (hc : 0 < c) (hcn : Nat.Coprime c (Module.finrank ℚ L))
    (hSupport : ∀ q : Nat.Primes, (q : ℤ) ∣ NumberField.discr L → (q : ℕ) ∣ c) :
    (NumberField.discr L).natAbs ≤ c ^ Module.finrank ℚ L := by
  have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp
    (differentIdeal_dvd_span_of_coprime_support L c hc hcn hSupport))
  rw [NumberField.absNorm_differentIdeal L (𝓞 L),
    Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank] at h
  exact Nat.le_of_dvd (pow_pos hc _) h

end AlgebraicNumberTheory.Discriminant

end

end
