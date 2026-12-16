-- Ported and assembled for Lean 4.36.0. Upstream attribution and terms in vendor/README.md.
module

public import Mathlib.SetTheory.Cardinal.Finite
public import DZ436.P0148
public import DZ436.P0154

@[expose] public section

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.ThetaFirstIdentity
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The Lubin–Tate endomorphism commutation law: the first theta identity in equal characteristic

For the normalization `pi = T` and `bar_pi = u⁻¹ T`, this file constructs
the Lubin--Tate endomorphism `[u]` over the base integer ring `k[[T]]` and
proves the first identity of Corollary the Lubin–Tate endomorphism commutation law,

`theta^phi = theta o [u]`.

The endomorphism `[u]` is constructed independently from `theta`: its
linear coefficient is `u`, and its higher additive coefficients are the
unique contracting solutions forced by commutation with
`Y^q + bar_pi Y`.
-/

noncomputable section

open scoped PowerSeries


universe u v

namespace LubinTate
namespace EqualCharacteristic

variable {k : Type u} [Field k] [Finite k]

/-- The source prime `bar_pi = u⁻¹ T`, before extension of coefficients to
the completed maximal unramified ring. -/
noncomputable def equalCharacteristicSourceUniformizer
    (u : k⟦X⟧ˣ) : k⟦X⟧ :=
  ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * PowerSeries.X

/-- The contracting coefficient obtained after dividing the commutation
equation for `[u]` by `bar_pi`. -/
noncomputable def equalCharacteristicSourceBracketGamma
    (u : k⟦X⟧ˣ) (j : ℕ) : k⟦X⟧ :=
  (u : k⟦X⟧) *
    ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ (Nat.card k ^ j) *
      PowerSeries.X ^ (Nat.card k ^ j - 1)

/-- Positive-index source bracket gamma terms have zero constant coefficient. -/
theorem equalCharacteristicSourceBracketGamma_constantCoeff
    (u : k⟦X⟧ˣ) (j : ℕ) (hj : 0 < j) :
    PowerSeries.coeff 0 (equalCharacteristicSourceBracketGamma u j) = 0 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 0 < Nat.card k ^ j - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hj.ne' hq)
  simp [equalCharacteristicSourceBracketGamma, hpow.ne']

/-- The numerator on the right of the coefficient equation for `[u]`. -/
noncomputable def equalCharacteristicSourceBracketNumerator
    (a : k⟦X⟧) : k⟦X⟧ :=
  a - a ^ Nat.card k

/-- The source bracket numerator has zero constant coefficient. -/
theorem equalCharacteristicSourceBracketNumerator_constantCoeff
    (a : k⟦X⟧) :
    PowerSeries.coeff 0 (equalCharacteristicSourceBracketNumerator a) = 0 := by
  let : Fintype k := Fintype.ofFinite k
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
    equalCharacteristicSourceBracketNumerator,
    map_sub, map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card, sub_self]

/-- Division of `a-a^q` by `bar_pi = u⁻¹T`. -/
noncomputable def equalCharacteristicSourceBracketBeta
    (u : k⟦X⟧ˣ) (a : k⟦X⟧) : k⟦X⟧ :=
  (u : k⟦X⟧) *
    equalCharacteristicPowerSeriesTail
      (equalCharacteristicSourceBracketNumerator a)

/-- The additive coefficients of the Lubin--Tate endomorphism `[u]` for
the source series `Y^q + (u⁻¹T)Y`. -/
noncomputable def equalCharacteristicSourceBracketCoefficient
    (u : k⟦X⟧ˣ) : ℕ → k⟦X⟧
  | 0 => (u : k⟦X⟧)
  | j + 1 =>
      contractingFrobeniusEquationSolution (R := k)
        (RingHom.id k)
        (equalCharacteristicSourceBracketGamma u (j + 1))
        (equalCharacteristicSourceBracketBeta u
          (equalCharacteristicSourceBracketCoefficient u j))

omit [Finite k] in
/-- The zeroth source bracket coefficient is the source unit itself. -/
@[simp]
theorem equalCharacteristicSourceBracketCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicSourceBracketCoefficient u 0 = (u : k⟦X⟧) :=
  rfl

/-- Successive source bracket coefficients satisfy the defining Artin–Schreier equation. -/
theorem equalCharacteristicSourceBracketCoefficient_succ_equation
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicSourceBracketCoefficient u (j + 1) -
        equalCharacteristicSourceBracketGamma u (j + 1) *
          equalCharacteristicSourceBracketCoefficient u (j + 1) =
      equalCharacteristicSourceBracketBeta u
        (equalCharacteristicSourceBracketCoefficient u j) := by
  rw [equalCharacteristicSourceBracketCoefficient]
  have hgamma := equalCharacteristicSourceBracketGamma_constantCoeff
    u (j + 1) (Nat.zero_lt_succ j)
  apply (sub_eq_iff_eq_add).2
  simpa using
    (contractingFrobeniusEquationSolution_spec (R := k)
      (RingHom.id k)
      (equalCharacteristicSourceBracketGamma u (j + 1))
      (equalCharacteristicSourceBracketBeta u
        (equalCharacteristicSourceBracketCoefficient u j)) hgamma)

/-- The coefficient comparison equivalent to commutation of `[u]` with
`Y^q + bar_pi Y`. -/
theorem equalCharacteristicSourceBracketCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicSourceUniformizer u *
          equalCharacteristicSourceBracketCoefficient u (j + 1) -
        equalCharacteristicSourceUniformizer u ^
            (Nat.card k ^ (j + 1)) *
          equalCharacteristicSourceBracketCoefficient u (j + 1) =
      equalCharacteristicSourceBracketCoefficient u j -
        equalCharacteristicSourceBracketCoefficient u j ^ Nat.card k := by
  let qj := Nat.card k ^ (j + 1)
  let a := equalCharacteristicSourceBracketCoefficient u (j + 1)
  let b := equalCharacteristicSourceBracketCoefficient u j
  let v : k⟦X⟧ := ((u⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)
  have hqj : 1 ≤ qj := by
    exact Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ Nat.card_pos.ne')
  have hvu : v * (u : k⟦X⟧) = 1 := by
    change (((u⁻¹ * u : k⟦X⟧ˣ) : k⟦X⟧)) = 1
    simp
  have hpiGamma :
      equalCharacteristicSourceUniformizer u *
          equalCharacteristicSourceBracketGamma u (j + 1) =
        equalCharacteristicSourceUniformizer u ^ qj := by
    rw [equalCharacteristicSourceUniformizer,
      equalCharacteristicSourceBracketGamma, mul_pow]
    change (v * PowerSeries.X) *
        ((u : k⟦X⟧) * v ^ qj * PowerSeries.X ^ (qj - 1)) =
      v ^ qj * PowerSeries.X ^ qj
    calc
      _ = (v * (u : k⟦X⟧)) * v ^ qj *
          (PowerSeries.X ^ (qj - 1) * PowerSeries.X) := by
            ac_rfl
      _ = v ^ qj * PowerSeries.X ^ qj := by
        rw [hvu, one_mul, ← pow_succ, Nat.sub_add_cancel hqj]
  have htail :
      PowerSeries.X *
          equalCharacteristicPowerSeriesTail
            (equalCharacteristicSourceBracketNumerator b) =
        equalCharacteristicSourceBracketNumerator b := by
    have hsplit := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C
      (equalCharacteristicSourceBracketNumerator b)
    rw [equalCharacteristicSourceBracketNumerator_constantCoeff] at hsplit
    simpa only [map_zero, add_zero] using hsplit.symm
  have hpiBeta :
      equalCharacteristicSourceUniformizer u *
          equalCharacteristicSourceBracketBeta u b =
        equalCharacteristicSourceBracketNumerator b := by
    rw [equalCharacteristicSourceUniformizer,
      equalCharacteristicSourceBracketBeta]
    change (v * PowerSeries.X) *
        ((u : k⟦X⟧) *
          equalCharacteristicPowerSeriesTail
            (equalCharacteristicSourceBracketNumerator b)) = _
    calc
      _ = (v * (u : k⟦X⟧)) *
          (PowerSeries.X *
            equalCharacteristicPowerSeriesTail
              (equalCharacteristicSourceBracketNumerator b)) := by
            ac_rfl
      _ = _ := by rw [hvu, one_mul, htail]
  have hrec := congrArg
    (fun z : k⟦X⟧ ↦ equalCharacteristicSourceUniformizer u * z)
    (equalCharacteristicSourceBracketCoefficient_succ_equation u j)
  change equalCharacteristicSourceUniformizer u *
      (a - equalCharacteristicSourceBracketGamma u (j + 1) * a) =
    equalCharacteristicSourceUniformizer u *
      equalCharacteristicSourceBracketBeta u b at hrec
  rw [mul_sub, ← mul_assoc, hpiGamma, hpiBeta] at hrec
  simpa [a, b, qj, equalCharacteristicSourceBracketNumerator] using hrec

/-- The Lubin--Tate endomorphism `[u]` over the base integer ring. -/
noncomputable def equalCharacteristicSourceBracket
    (u : k⟦X⟧ˣ) : (k⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicSourceBracketCoefficient u)

/-- The source bracket coefficient at `q ^ j` is its `j`th recursive coefficient. -/
@[simp]
theorem equalCharacteristicSourceBracket_coeff_pow
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicSourceBracket u) =
      equalCharacteristicSourceBracketCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k _ j

/-- The source bracket has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicSourceBracket_constantCoeff
    (u : k⟦X⟧ˣ) :
    PowerSeries.constantCoeff (equalCharacteristicSourceBracket u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The source bracket may be substituted into another power series. -/
theorem equalCharacteristicSourceBracket_hasSubst
    (u : k⟦X⟧ˣ) :
    PowerSeries.HasSubst (equalCharacteristicSourceBracket u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicSourceBracket_constantCoeff u)

/-- Coefficients of `[u]` after passing to the completed maximal unramified
integer ring. -/
noncomputable def equalCharacteristicCompletedSourceBracketCoefficient
    (u : k⟦X⟧ˣ) (j : ℕ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
    (equalCharacteristicSourceBracketCoefficient u j)

/-- The same base-defined Lubin--Tate endomorphism `[u]`, viewed over the
completed maximal unramified integer ring. -/
noncomputable def equalCharacteristicCompletedSourceBracket
    (u : k⟦X⟧ˣ) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicCompletedSourceBracketCoefficient u)

/-- The completed source bracket records its `j`th coefficient at exponent `q ^ j`. -/
@[simp]
theorem equalCharacteristicCompletedSourceBracket_coeff_pow
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicCompletedSourceBracket u) =
      equalCharacteristicCompletedSourceBracketCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k _ j

/-- The completed source bracket has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicCompletedSourceBracket_constantCoeff
    (u : k⟦X⟧ˣ) :
    PowerSeries.constantCoeff
        (equalCharacteristicCompletedSourceBracket u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The completed source bracket is valid as a substitution series. -/
theorem equalCharacteristicCompletedSourceBracket_hasSubst
    (u : k⟦X⟧ˣ) :
    PowerSeries.HasSubst (equalCharacteristicCompletedSourceBracket u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicCompletedSourceBracket_constantCoeff u)

omit [Finite k] in
/-- The zeroth completed bracket coefficient is the scalar extension of the source unit. -/
@[simp]
theorem equalCharacteristicCompletedSourceBracketCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicCompletedSourceBracketCoefficient u 0 =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) (u : k⟦X⟧) := by
  simp [equalCharacteristicCompletedSourceBracketCoefficient]

omit [Finite k] in
/-- Scalar extension sends the source uniformizer to its completed counterpart. -/
theorem equalCharacteristicSourceUniformizer_map
    (u : k⟦X⟧ˣ) :
    PowerSeries.map (algebraMap k (AlgebraicClosure k))
        (equalCharacteristicSourceUniformizer u) =
      equalCharacteristicCompletedSourceUniformizer u := by
  simp [equalCharacteristicSourceUniformizer,
    equalCharacteristicCompletedSourceUniformizer]

/-- Frobenius fixes every coefficient coming from the base integer ring. -/
theorem equalCharacteristicPowerSeriesFrobenius_map_algebraMap
    (a : k⟦X⟧) :
    equalCharacteristicPowerSeriesFrobenius k
        (PowerSeries.map (algebraMap k (AlgebraicClosure k)) a) =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) a := by
  let : Fintype k := Fintype.ofFinite k
  apply PowerSeries.ext
  intro n
  rw [equalCharacteristicPowerSeriesFrobenius_coeff,
    PowerSeries.coeff_map]
  calc
    (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff n a)) ^
          Nat.card k =
        algebraMap k (AlgebraicClosure k)
          ((PowerSeries.coeff n a) ^ Nat.card k) := by
            rw [map_pow]
    _ = _ := by
      rw [Nat.card_eq_fintype_card,
        FiniteField.pow_card]

/-- In particular the base-defined endomorphism `[u]` is fixed by
coefficient Frobenius. -/
theorem equalCharacteristicCompletedSourceBracket_frobenius
    (u : k⟦X⟧ˣ) :
    PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (equalCharacteristicCompletedSourceBracket u) =
      equalCharacteristicCompletedSourceBracket u := by
  rw [equalCharacteristicCompletedSourceBracket,
    equalCharacteristicQAdditiveSeries_map]
  congr 1
  funext j
  exact equalCharacteristicPowerSeriesFrobenius_map_algebraMap
    (equalCharacteristicSourceBracketCoefficient u j)

/-- The coefficient equation for `[u]`, after extension to the completed
maximal unramified integer ring. -/
theorem equalCharacteristicCompletedSourceBracketCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicCompletedSourceUniformizer u *
          equalCharacteristicCompletedSourceBracketCoefficient u (j + 1) -
        equalCharacteristicCompletedSourceUniformizer u ^
            (Nat.card k ^ (j + 1)) *
          equalCharacteristicCompletedSourceBracketCoefficient u (j + 1) =
      equalCharacteristicCompletedSourceBracketCoefficient u j -
        equalCharacteristicCompletedSourceBracketCoefficient u j ^ Nat.card k := by
  have h := congrArg
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)))
    (equalCharacteristicSourceBracketCoefficient_succ_comparison u j)
  simpa [equalCharacteristicCompletedSourceBracketCoefficient,
    map_sub, map_mul, map_pow,
    equalCharacteristicSourceUniformizer_map] using h

/-- The Lubin–Tate endomorphism commutation law: the independently constructed `[u]` commutes with the
source Lubin--Tate series `Y^q + (u⁻¹T)Y`. -/
theorem equalCharacteristicCompletedSourceBracket_commutes
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst (equalCharacteristicCompletedSourceBracket u)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicCompletedSourceUniformizer u)) =
      PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicCompletedSourceUniformizer u))
        (equalCharacteristicCompletedSourceBracket u) := by
  rw [equalCharacteristicCompletedSourceBracket,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
  congr 1
  funext j
  cases j with
  | zero =>
      simp [equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicLubinTateSubstitutionCoefficient, mul_comm]
  | succ j =>
      rw [equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicLubinTateSubstitutionCoefficient]
      have h :=
        equalCharacteristicCompletedSourceBracketCoefficient_succ_comparison
          u j
      linear_combination h

section QAdditiveComposition

variable {R : Type v} [CommRing R] [Nontrivial R] [Algebra k R]

/-- A `q^i`-th power shifts additive exponents by `i`; the coefficient at
`q^n` is zero for `n<i` and otherwise is the `q^i`-th power of the
coefficient at `q^(n-i)`. -/
theorem equalCharacteristicQAdditiveSeries_pow_card_pow
    (a : ℕ → R) (i : ℕ) :
    equalCharacteristicQAdditiveSeries k a ^ (Nat.card k ^ i) =
      equalCharacteristicQAdditiveSeries k (fun n ↦
        if i ≤ n then a (n - i) ^ (Nat.card k ^ i) else 0) := by
  induction i with
  | zero =>
      simp
  | succ i ih =>
      rw [pow_succ, pow_mul, ih,
        equalCharacteristicQAdditiveSeries_pow_card]
      congr 1
      funext n
      cases n with
      | zero =>
          simp [equalCharacteristicQAdditiveShift]
      | succ n =>
          by_cases hin : i ≤ n
          · have hisucc : i + 1 ≤ n + 1 := Nat.succ_le_succ hin
            simp [equalCharacteristicQAdditiveShift, hin, hisucc,
              pow_mul]
          · have hisucc : ¬ i + 1 ≤ n + 1 := by omega
            simp [equalCharacteristicQAdditiveShift, hin, hisucc,
              Nat.card_pos.ne']

/-- Coefficient form of the preceding shift formula. -/
theorem equalCharacteristicQAdditiveSeries_pow_card_pow_coeff
    (a : ℕ → R) (i n : ℕ) :
    PowerSeries.coeff (Nat.card k ^ n)
        (equalCharacteristicQAdditiveSeries k a ^ (Nat.card k ^ i)) =
      if i ≤ n then a (n - i) ^ (Nat.card k ^ i) else 0 := by
  rw [equalCharacteristicQAdditiveSeries_pow_card_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow]

/-- The finite convolution of coefficients occurring in the composition
of two `q`-additive series. -/
def equalCharacteristicQAdditiveCompositionCoefficient
    (b a : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1),
    b i * a (n - i) ^ (Nat.card k ^ i)

/-- Composition of two `q`-additive series is again `q`-additive, with the
usual finite Frobenius convolution of coefficients. -/
theorem equalCharacteristicQAdditiveSeries_subst_qAdditiveSeries
    (b a : ℕ → R) :
    PowerSeries.subst (equalCharacteristicQAdditiveSeries k a)
        (equalCharacteristicQAdditiveSeries k b) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicQAdditiveCompositionCoefficient (k := k) b a) := by
  let A := equalCharacteristicQAdditiveSeries k a
  let B := equalCharacteristicQAdditiveSeries k b
  have hA : PowerSeries.HasSubst A :=
    PowerSeries.HasSubst.of_constantCoeff_zero'
      (equalCharacteristicQAdditiveSeries_constantCoeff k a)
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨r, rfl⟩ := hn
    rw [equalCharacteristicQAdditiveSeries_coeff_pow,
      PowerSeries.coeff_subst' hA]
    let F : ℕ → R := fun d ↦
      PowerSeries.coeff d B •
        PowerSeries.coeff (Nat.card k ^ r) (A ^ d)
    change ∑ᶠ d : ℕ, F d = _
    have hsupport : Function.support F ⊆
        (((Finset.range (r + 1)).image (fun i ↦ Nat.card k ^ i) :
          Finset ℕ) : Set ℕ) := by
      intro d hd
      change F d ≠ 0 at hd
      by_cases hde : IsEqualCharacteristicAdditiveExponent k d
      · obtain ⟨i, rfl⟩ := hde
        by_cases hir : i ≤ r
        · exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hir), rfl⟩)
        · have hzero :=
            equalCharacteristicQAdditiveSeries_pow_card_pow_coeff
              (k := k) a i r
          rw [ite_eq_right hir] at hzero
          simp [F, A, hzero] at hd
      · have hzero :=
          equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde
        simp [F, B, hzero] at hd
    rw [finsum_eq_sum_of_support_subset F hsupport,
      Finset.sum_image]
    · simp only [F, A, B,
        equalCharacteristicQAdditiveSeries_coeff_pow,
        equalCharacteristicQAdditiveSeries_pow_card_pow_coeff,
        equalCharacteristicQAdditiveCompositionCoefficient]
      apply Finset.sum_congr rfl
      intro i hi
      have hir : i ≤ r := by
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [hir, smul_eq_mul]
    · intro i hi j hj hij
      exact (natCard_pow_injective k hij)
  · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn,
      PowerSeries.coeff_subst' hA,
      finsum_eq_zero_of_forall_eq_zero]
    intro d
    by_cases hde : IsEqualCharacteristicAdditiveExponent k d
    · obtain ⟨i, rfl⟩ := hde
      rw [equalCharacteristicQAdditiveSeries_pow_card_pow]
      have hzero := equalCharacteristicQAdditiveSeries_coeff_eq_zero
        k (fun m ↦ if i ≤ m then a (m - i) ^ (Nat.card k ^ i) else 0)
        n hn
      simp [hzero]
    · rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k b d hde]
      simp

end QAdditiveComposition

/-- Coefficients of `theta o [u]`.  The sum is finite at every additive
exponent. -/
noncomputable def equalCharacteristicThetaAfterBracketCoefficient
    (u : k⟦X⟧ˣ) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicQAdditiveCompositionCoefficient (k := k)
    (equalCharacteristicThetaCoefficient u)
    (equalCharacteristicCompletedSourceBracketCoefficient u)

/-- The formal composite `theta o [u]` is the additive series with the
preceding finite convolution coefficients. -/
theorem equalCharacteristicThetaSeries_subst_sourceBracket
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst (equalCharacteristicCompletedSourceBracket u)
        (equalCharacteristicThetaSeries u) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicThetaAfterBracketCoefficient u) := by
  exact equalCharacteristicQAdditiveSeries_subst_qAdditiveSeries
    (k := k) (equalCharacteristicThetaCoefficient u)
    (equalCharacteristicCompletedSourceBracketCoefficient u)

/-- The linear term of `theta o [u]` is `phi(b₀)`, by the semilinear
equation `phi(b₀)=u b₀`. -/
theorem equalCharacteristicThetaAfterBracketCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicThetaAfterBracketCoefficient u 0 =
      equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicThetaCoefficient u 0) := by
  have hsemi := equalCharacteristicPowerSeriesFrobenius_semilinearUnit
    (k := k) (u : k⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero)
  rw [equalCharacteristicThetaCoefficient_zero]
  simpa [equalCharacteristicThetaAfterBracketCoefficient,
    equalCharacteristicQAdditiveCompositionCoefficient,
    equalCharacteristicCompletedSourceBracketCoefficient] using
    (mul_comm _ (PowerSeries.map (algebraMap k (AlgebraicClosure k))
      (u : k⟦X⟧))).trans hsemi.symm

/-- The first-identity candidate `theta o [u]` satisfies the same
Frobenius-intertwining equation as `theta^phi`.  This is the formal-series
calculation in the proof of Corollary the Lubin–Tate endomorphism commutation law. -/
theorem equalCharacteristicThetaSeries_subst_sourceBracket_intertwines
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicCompletedSourceUniformizer u))
        (PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
          (PowerSeries.subst (equalCharacteristicCompletedSourceBracket u)
            (equalCharacteristicThetaSeries u))) =
      PowerSeries.subst
        (PowerSeries.subst (equalCharacteristicCompletedSourceBracket u)
          (equalCharacteristicThetaSeries u))
        (equalCharacteristicCompletedLubinTateSeries
          (k := k) PowerSeries.X) := by
  let H := equalCharacteristicCompletedSourceBracket u
  let Ebar := equalCharacteristicCompletedLubinTateSeries (k := k)
    (equalCharacteristicCompletedSourceUniformizer u)
  let E := equalCharacteristicCompletedLubinTateSeries
    (k := k) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let Theta := equalCharacteristicThetaSeries u
  let ThetaF := equalCharacteristicThetaSeriesFrobenius u
  have hH : PowerSeries.HasSubst H :=
    equalCharacteristicCompletedSourceBracket_hasSubst u
  have hEbar : PowerSeries.HasSubst Ebar :=
    equalCharacteristicCompletedLubinTateSeries_hasSubst
      (equalCharacteristicCompletedSourceUniformizer u)
  have hTheta : PowerSeries.HasSubst Theta :=
    equalCharacteristicThetaSeries_hasSubst u
  have hmap :
      PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
          (PowerSeries.subst H Theta) =
        PowerSeries.subst H ThetaF := by
    change (PowerSeries.subst H Theta).map
        (equalCharacteristicPowerSeriesFrobenius k) = _
    rw [PowerSeries.map_subst hH]
    have hHfixed :
        PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k) H = H := by
      simpa only [H] using
        equalCharacteristicCompletedSourceBracket_frobenius u
    change MvPowerSeries.map
        (equalCharacteristicPowerSeriesFrobenius k) H = H at hHfixed
    rw [hHfixed]
    rfl
  change PowerSeries.subst Ebar
      (PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (PowerSeries.subst H Theta)) =
    PowerSeries.subst (PowerSeries.subst H Theta) E
  calc
    _ = PowerSeries.subst Ebar (PowerSeries.subst H ThetaF) := by rw [hmap]
    _ = PowerSeries.subst (PowerSeries.subst Ebar H) ThetaF :=
      PowerSeries.subst_comp_subst_apply hH hEbar ThetaF
    _ = PowerSeries.subst (PowerSeries.subst H Ebar) ThetaF := by
      rw [equalCharacteristicCompletedSourceBracket_commutes u]
    _ = PowerSeries.subst H (PowerSeries.subst Ebar ThetaF) :=
      (PowerSeries.subst_comp_subst_apply hEbar hH ThetaF).symm
    _ = PowerSeries.subst H (PowerSeries.subst Theta E) := by
      rw [equalCharacteristicThetaSeries_intertwines u]
    _ = PowerSeries.subst (PowerSeries.subst H Theta) E :=
      PowerSeries.subst_comp_subst_apply hTheta hH E

/-- Reading the coefficient at `q^(j+1)` in a `q`-additive Frobenius
intertwiner gives exactly the contracting recursion from the contracting Frobenius equation. -/
theorem equalCharacteristicQAdditiveIntertwiner_succ_comparison
    (u : k⟦X⟧ˣ)
    (c : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hintertwines :
      PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicCompletedSourceUniformizer u))
          (equalCharacteristicQAdditiveSeries k
            (fun i ↦ equalCharacteristicPowerSeriesFrobenius k (c i))) =
        PowerSeries.subst (equalCharacteristicQAdditiveSeries k c)
          (equalCharacteristicCompletedLubinTateSeries
            (k := k) PowerSeries.X))
    (j : ℕ) :
    PowerSeries.X * c (j + 1) -
        equalCharacteristicCompletedSourceUniformizer u ^
            (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) =
      equalCharacteristicPowerSeriesFrobenius k (c j) -
        c j ^ Nat.card k := by
  rw [equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries]
    at hintertwines
  have hcoeff := congrArg
    (PowerSeries.coeff (Nat.card k ^ (j + 1))) hintertwines
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicLubinTateSubstitutionCoefficient,
    equalCharacteristicLubinTatePostcompositionCoefficient] at hcoeff
  linear_combination -hcoeff

/-- Two `q`-additive Frobenius intertwiners with the same linear
coefficient coincide.  This is the uniqueness step of the contracting Frobenius equation,
in the coefficient recursion used by Corollary the Lubin–Tate endomorphism commutation law. -/
theorem equalCharacteristicQAdditiveIntertwinerCoefficient_unique
    (u : k⟦X⟧ˣ)
    (c d : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hzero : c 0 = d 0)
    (hc : ∀ j : ℕ,
      PowerSeries.X * c (j + 1) -
          equalCharacteristicCompletedSourceUniformizer u ^
              (Nat.card k ^ (j + 1)) *
            equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) =
        equalCharacteristicPowerSeriesFrobenius k (c j) -
          c j ^ Nat.card k)
    (hd : ∀ j : ℕ,
      PowerSeries.X * d (j + 1) -
          equalCharacteristicCompletedSourceUniformizer u ^
              (Nat.card k ^ (j + 1)) *
            equalCharacteristicPowerSeriesFrobenius k (d (j + 1)) =
        equalCharacteristicPowerSeriesFrobenius k (d j) -
          d j ^ Nat.card k) :
    c = d := by
  funext j
  induction j with
  | zero => exact hzero
  | succ j ih =>
      have hcj := hc j
      have hdj := hd j
      rw [ih] at hcj
      let delta := c (j + 1) - d (j + 1)
      have hdiff :
          PowerSeries.X * delta -
              equalCharacteristicCompletedSourceUniformizer u ^
                  (Nat.card k ^ (j + 1)) *
                equalCharacteristicPowerSeriesFrobenius k delta = 0 := by
        dsimp only [delta]
        rw [map_sub]
        linear_combination hcj - hdj
      have hhom :
          delta - equalCharacteristicThetaGamma u (j + 1) *
              equalCharacteristicPowerSeriesFrobenius k delta = 0 := by
        apply PowerSeries.X_mul_injective
        change PowerSeries.X *
            (delta - equalCharacteristicThetaGamma u (j + 1) *
              equalCharacteristicPowerSeriesFrobenius k delta) =
          PowerSeries.X * 0
        rw [mul_sub, ← mul_assoc,
          equalCharacteristicThetaGamma_mul_X u (j + 1)
            (Nat.zero_lt_succ j), mul_zero]
        exact hdiff
      have hgamma := equalCharacteristicThetaGamma_constantCoeff u
        (j + 1) (Nat.zero_lt_succ j)
      have hunique := existsUnique_contractingFrobeniusEquation
        (equalCharacteristicCoefficientFrobenius k).toRingHom
        (equalCharacteristicThetaGamma u (j + 1)) 0 hgamma
      have hzeroSolution :
          (0 : (AlgebraicClosure k)⟦X⟧) -
              equalCharacteristicThetaGamma u (j + 1) *
                equalCharacteristicPowerSeriesFrobenius k 0 = 0 := by
        simp
      have hdelta : delta = 0 :=
        hunique.unique hhom hzeroSolution
      exact sub_eq_zero.mp (by simpa only [delta] using hdelta)

/-- The source prime is fixed by arithmetic Frobenius because it is
defined over the base field. -/
theorem equalCharacteristicCompletedSourceUniformizer_frobenius
    (u : k⟦X⟧ˣ) :
    equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicCompletedSourceUniformizer u) =
      equalCharacteristicCompletedSourceUniformizer u := by
  rw [← equalCharacteristicSourceUniformizer_map]
  exact equalCharacteristicPowerSeriesFrobenius_map_algebraMap
    (equalCharacteristicSourceUniformizer u)

/-- Applying Frobenius to theta's defining coefficient comparison gives
the recursion for the coefficient sequence of `theta^phi`. -/
theorem equalCharacteristicThetaFrobeniusCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaCoefficient u (j + 1)) -
        equalCharacteristicCompletedSourceUniformizer u ^
            (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicPowerSeriesFrobenius k
              (equalCharacteristicThetaCoefficient u (j + 1))) =
      equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaCoefficient u j)) -
        equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaCoefficient u j) ^ Nat.card k := by
  have h := congrArg (equalCharacteristicPowerSeriesFrobenius k)
    (equalCharacteristicThetaCoefficient_succ_comparison u j)
  simpa [map_sub, map_mul, map_pow,
    equalCharacteristicThetaBetaNumerator,
    equalCharacteristicPowerSeriesFrobenius_X,
    equalCharacteristicCompletedSourceUniformizer_frobenius] using h

/-- The finite convolution coefficients of `theta o [u]` satisfy the same
recursion, because `[u]` commutes with the source Lubin--Tate series. -/
theorem equalCharacteristicThetaAfterBracketCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicThetaAfterBracketCoefficient u (j + 1) -
        equalCharacteristicCompletedSourceUniformizer u ^
            (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicThetaAfterBracketCoefficient u (j + 1)) =
      equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicThetaAfterBracketCoefficient u j) -
        equalCharacteristicThetaAfterBracketCoefficient u j ^ Nat.card k := by
  have hintertwines :=
    equalCharacteristicThetaSeries_subst_sourceBracket_intertwines u
  rw [equalCharacteristicThetaSeries_subst_sourceBracket,
    equalCharacteristicQAdditiveSeries_map] at hintertwines
  exact equalCharacteristicQAdditiveIntertwiner_succ_comparison
    u (equalCharacteristicThetaAfterBracketCoefficient u)
      hintertwines j

/-- The Lubin–Tate endomorphism commutation law, first theta identity in the equal-characteristic
specialization:

`theta^phi = theta o [u]`.

Here `[u]` is the base-defined Lubin--Tate endomorphism constructed above,
not a series defined from the desired identity. -/
theorem equalCharacteristicThetaSeriesFrobenius_eq_subst_sourceBracket
    (u : k⟦X⟧ˣ) :
    equalCharacteristicThetaSeriesFrobenius u =
      PowerSeries.subst (equalCharacteristicCompletedSourceBracket u)
        (equalCharacteristicThetaSeries u) := by
  have hcoeff :
      (fun j ↦ equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicThetaCoefficient u j)) =
      equalCharacteristicThetaAfterBracketCoefficient u :=
    equalCharacteristicQAdditiveIntertwinerCoefficient_unique u
      (fun j ↦ equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicThetaCoefficient u j))
      (equalCharacteristicThetaAfterBracketCoefficient u)
      (equalCharacteristicThetaAfterBracketCoefficient_zero u).symm
      (equalCharacteristicThetaFrobeniusCoefficient_succ_comparison u)
      (equalCharacteristicThetaAfterBracketCoefficient_succ_comparison u)
  rw [equalCharacteristicThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicThetaSeries_subst_sourceBracket]
  exact congrArg (equalCharacteristicQAdditiveSeries k) hcoeff

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.Theta.All
section










/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/







set_option autoImplicit false

/-!
# The theta construction in equal-characteristic Lubin--Tate theory

Public aggregate for theta coefficients, the theta series, evaluation, and
the first theta identity.
-/

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.ThetaAtCompletedLevel
section









/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/






set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: theta at a completed Lubin--Tate level

This file evaluates the theta series analytically at the chosen primitive
division point in the completed level field.
-/

noncomputable section

open Filter
open scoped LaurentSeries NNReal PowerSeries PowerSeries.WithPiTopology
  Topology Valued WithZero


universe u v

namespace LubinTate
namespace EqualCharacteristic

open LocalFieldTheory.DiscreteValuationField

variable {K : Type u} [Field K]

noncomputable local instance equalCharacteristicThetaAtLevelBaseValuationIsNontrivial
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).IsNontrivial :=
  equalCharacteristicCompletedBaseValuationIsNontrivial F.residueField

noncomputable local instance equalCharacteristicThetaAtLevelBaseValuationRankOne
    (F : LocalField.{u, v} K) :
    (Valued.v : Valuation
      (equalCharacteristicCompletedUnramifiedField F.residueField) ℤᵐ⁰).RankOne :=
  equalCharacteristicCompletedBaseValuationRankOne F.residueField

noncomputable local instance equalCharacteristicThetaAtLevelBaseNormedField
    (F : LocalField.{u, v} K) :
    NontriviallyNormedField
      (equalCharacteristicCompletedUnramifiedField F.residueField) :=
  equalCharacteristicCompletedBaseNormedField F.residueField

noncomputable local instance equalCharacteristicThetaAtLevelNormedField
    (F : LocalField.{u, v} K) (n : ℕ) :
    NontriviallyNormedField (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelNormedField F n

noncomputable local instance equalCharacteristicThetaAtLevelIsUltrametric
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUltrametricDist (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelIsUltrametric F n

noncomputable local instance equalCharacteristicThetaAtLevelCompleteSpace
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCompleteSpace F n

noncomputable local instance equalCharacteristicThetaAtLevelValued
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued (equalCharacteristicCompletedLevelField F n) ℝ≥0 :=
  equalCharacteristicCompletedLevelValued F n

noncomputable local instance equalCharacteristicThetaAtLevelLinearTopology
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsLinearTopology
      (Valued.integer (equalCharacteristicCompletedLevelField F n))
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerLinearTopology

noncomputable local instance equalCharacteristicThetaAtLevelCompleteInteger
    (F : LocalField.{u, v} K) (n : ℕ) :
    CompleteSpace
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerCompleteSpace

noncomputable local instance equalCharacteristicThetaAtLevelUniformAddGroup
    (F : LocalField.{u, v} K) (n : ℕ) :
    IsUniformAddGroup
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  valuedIntegerIsUniformAddGroup

/-- The integral inclusion from the completed maximal-unramified base into
the completed level field.  Integrality is preserved because the spectral
norm extends the base norm. -/
noncomputable def equalCharacteristicCompletedBaseIntegerToLevel
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued.integer
        (equalCharacteristicCompletedUnramifiedField F.residueField) →+*
      Valued.integer (equalCharacteristicCompletedLevelField F n) where
  toFun x := ⟨algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) x, by
    change ‖algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) (x :
        equalCharacteristicCompletedUnramifiedField F.residueField)‖₊ ≤ 1
    exact_mod_cast (show ‖algebraMap
      (equalCharacteristicCompletedUnramifiedField F.residueField)
      (equalCharacteristicCompletedLevelField F n) (x :
        equalCharacteristicCompletedUnramifiedField F.residueField)‖ ≤ 1 by
          change spectralNorm
            (equalCharacteristicCompletedUnramifiedField F.residueField)
            (equalCharacteristicCompletedLevelField F n)
            (algebraMap
              (equalCharacteristicCompletedUnramifiedField F.residueField)
              (equalCharacteristicCompletedLevelField F n) (x :
                equalCharacteristicCompletedUnramifiedField
                  F.residueField)) ≤ 1
          rw [spectralNorm_extends,
            Valued.toNormedField.norm_le_one_iff]
          exact x.property)⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- Coefficients in `(AlgebraicClosure k)[[T]]`, analytically included in
the valuation ring of the completed level field. -/
noncomputable def equalCharacteristicCompletedLevelCoefficientHom
    (F : LocalField.{u, v} K) (n : ℕ) :
    (AlgebraicClosure F.residueField)⟦X⟧ →+*
      Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  (equalCharacteristicCompletedBaseIntegerToLevel F n).comp
    (powerSeriesEquivLaurentInteger
      (AlgebraicClosure F.residueField)).toRingHom

 noncomputable local instance equalCharacteristicThetaCoefficientUniformSpace
    (F : LocalField.{u, v} K) :
    UniformSpace ((AlgebraicClosure F.residueField)⟦X⟧) := ⊥

 theorem equalCharacteristicCompletedLevelCoefficientHom_continuous
    (F : LocalField.{u, v} K) (n : ℕ) :
    Continuous (equalCharacteristicCompletedLevelCoefficientHom F n) :=
  continuous_of_discreteTopology

 noncomputable local instance equalCharacteristicThetaAtLevelCoefficientAlgebra
    (F : LocalField.{u, v} K) (n : ℕ) :
    Algebra ((AlgebraicClosure F.residueField)⟦X⟧)
      (Valued.integer (equalCharacteristicCompletedLevelField F n)) :=
  (equalCharacteristicCompletedLevelCoefficientHom F n).toAlgebra

/-- Analytic evaluation of an outer power series at an integral,
topologically nilpotent point of the completed level field. -/
noncomputable def equalCharacteristicCompletedLevelEvaluation
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (ha : PowerSeries.HasEval a) :
    ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧ →+*
      Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  PowerSeries.eval₂Hom
    (equalCharacteristicCompletedLevelCoefficientHom_continuous F n) ha

/-- States the theorem `equalCharacteristicCompletedLevelEvaluation_X`. -/
@[simp]
theorem equalCharacteristicCompletedLevelEvaluation_X
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (ha : PowerSeries.HasEval a) :
    equalCharacteristicCompletedLevelEvaluation F n a ha PowerSeries.X = a := by
  rw [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]

/-- States the theorem `equalCharacteristicCompletedLevelEvaluation_C`. -/
@[simp]
theorem equalCharacteristicCompletedLevelEvaluation_C
    (F : LocalField.{u, v} K) (n : ℕ)
    (a : Valued.integer (equalCharacteristicCompletedLevelField F n))
    (ha : PowerSeries.HasEval a)
    (f : (AlgebraicClosure F.residueField)⟦X⟧) :
    equalCharacteristicCompletedLevelEvaluation F n a ha (PowerSeries.C f) =
      equalCharacteristicCompletedLevelCoefficientHom F n f := by
  rw [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]

/-- The image of `T` in the valuation ring of the completed level field. -/
noncomputable def equalCharacteristicCompletedLevelUniformizerInteger
    (F : LocalField.{u, v} K) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelCoefficientHom F n PowerSeries.X

/-- The genuine analytic value `theta(lambda_(n+1))`. -/
noncomputable def equalCharacteristicThetaAtCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicCompletedPrimitiveRootInteger F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicThetaSeries u)

/-- The coefficient expansion defining `theta(lambda_(n+1))` converges in
the completed level field. -/
theorem equalCharacteristicThetaAtCompletedPrimitiveRoot_hasSum
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    HasSum
      (fun m : ℕ ↦
        equalCharacteristicCompletedLevelCoefficientHom F n
            (PowerSeries.coeff m (equalCharacteristicThetaSeries u)) *
          equalCharacteristicCompletedPrimitiveRootInteger F n ^ m)
      (equalCharacteristicThetaAtCompletedPrimitiveRoot F u n) := by
  rw [equalCharacteristicThetaAtCompletedPrimitiveRoot,
    equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  exact PowerSeries.hasSum_eval₂
    (equalCharacteristicCompletedLevelCoefficientHom_continuous F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicThetaSeries u)

private theorem equalCharacteristicCompletedEvaluation_hasEval_of_hasSubst
    (F : LocalField.{u, v} K) (n : ℕ)
    [CharP K F.residueCharacteristic]
    (a : ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧)
    (ha : PowerSeries.HasSubst a) :
    PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedPrimitiveRootInteger F n)
        (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n) a) := by
  let hcoeff :=
    equalCharacteristicCompletedLevelCoefficientHom_continuous F n
  let hroot :=
    equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n
  have hformal : PowerSeries.HasEval a := ha.hasEval
  exact hformal.map
    (φ := equalCharacteristicCompletedLevelEvaluation F n
      (equalCharacteristicCompletedPrimitiveRootInteger F n) hroot)
    (by
      rw [equalCharacteristicCompletedLevelEvaluation,
        PowerSeries.coe_eval₂Hom]
      exact PowerSeries.continuous_eval₂ hcoeff hroot)

/-- The theta value is itself topologically nilpotent. -/
theorem equalCharacteristicThetaAtCompletedPrimitiveRoot_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicThetaAtCompletedPrimitiveRoot F u n) := by
  rw [equalCharacteristicThetaAtCompletedPrimitiveRoot]
  exact equalCharacteristicCompletedEvaluation_hasEval_of_hasSubst F n
    (equalCharacteristicThetaSeries u)
    (equalCharacteristicThetaSeries_hasSubst u)

/-- The analytic value `[u](lambda_(n+1))` of the source Lubin--Tate
endomorphism occurring in the first theta identity. -/
noncomputable def equalCharacteristicSourceBracketAtCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicCompletedPrimitiveRootInteger F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicCompletedSourceBracket u)

/-- The analytically evaluated bracket remains topologically nilpotent, so
theta can itself be evaluated at `[u](lambda_(n+1))`. -/
theorem equalCharacteristicSourceBracketAtCompletedPrimitiveRoot_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicSourceBracketAtCompletedPrimitiveRoot F u n) := by
  rw [equalCharacteristicSourceBracketAtCompletedPrimitiveRoot]
  exact equalCharacteristicCompletedEvaluation_hasEval_of_hasSubst F n
    (equalCharacteristicCompletedSourceBracket u)
    (equalCharacteristicCompletedSourceBracket_hasSubst u)

/-- Analytic evaluation commutes with a genuine formal substitution whose
inner series has nilpotent constant coefficient. -/
private theorem equalCharacteristicCompletedLevelEvaluation_subst
    (F : LocalField.{u, v} K) (n : ℕ)
    [CharP K F.residueCharacteristic]
    (a f : ((AlgebraicClosure F.residueField)⟦X⟧)⟦X⟧)
    (ha : PowerSeries.HasSubst a)
    (hroot : PowerSeries.HasEval
      (equalCharacteristicCompletedPrimitiveRootInteger F n))
    (haEval : PowerSeries.HasEval
      (equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedPrimitiveRootInteger F n) hroot a)) :
    equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedPrimitiveRootInteger F n) hroot
        (PowerSeries.subst a f) =
      equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicCompletedLevelEvaluation F n
          (equalCharacteristicCompletedPrimitiveRootInteger F n) hroot a)
        haEval f := by
  let R := (AlgebraicClosure F.residueField)⟦X⟧
  let S := Valued.integer (equalCharacteristicCompletedLevelField F n)
  simp only [equalCharacteristicCompletedLevelEvaluation,
    PowerSeries.coe_eval₂Hom]
  change PowerSeries.eval₂ (algebraMap R S)
      (equalCharacteristicCompletedPrimitiveRootInteger F n)
      (PowerSeries.subst a f) =
    PowerSeries.eval₂ (algebraMap R S)
      (PowerSeries.eval₂ (algebraMap R S)
        (equalCharacteristicCompletedPrimitiveRootInteger F n) a) f
  simpa only [PowerSeries.eval₂, PowerSeries.subst, Function.const_apply]
    using
      (MvPowerSeries.eval₂_subst
        (R := R) (S := R) (T := S)
        (a := fun _ : Unit ↦ a) ha.const
        (PowerSeries.hasEval hroot) f)

/-- The left side `theta^phi(lambda_(n+1))` of the first theta identity. -/
noncomputable def equalCharacteristicThetaFrobeniusAtCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicCompletedPrimitiveRootInteger F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicThetaSeriesFrobenius u)

/-- The completed theta-intertwining theorem, the first theta identity after genuine analytic
evaluation at the completed primitive point:

`theta^phi(lambda_(n+1)) = theta([u](lambda_(n+1)))`. -/
theorem equalCharacteristicTheta_firstIdentity_atCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicThetaFrobeniusAtCompletedPrimitiveRoot F u n =
      equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicSourceBracketAtCompletedPrimitiveRoot F u n)
        (equalCharacteristicSourceBracketAtCompletedPrimitiveRoot_hasEval
          F u n)
        (equalCharacteristicThetaSeries u) := by
  rw [equalCharacteristicThetaFrobeniusAtCompletedPrimitiveRoot,
    equalCharacteristicThetaSeriesFrobenius_eq_subst_sourceBracket]
  exact equalCharacteristicCompletedLevelEvaluation_subst F n
    (equalCharacteristicCompletedSourceBracket u)
    (equalCharacteristicThetaSeries u)
    (equalCharacteristicCompletedSourceBracket_hasSubst u)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicSourceBracketAtCompletedPrimitiveRoot_hasEval F u n)

/-- The analytic value of the source Lubin--Tate series
`Y^q + (u⁻¹T)Y` at the completed primitive root. -/
noncomputable def equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    Valued.integer (equalCharacteristicCompletedLevelField F n) :=
  equalCharacteristicCompletedLevelEvaluation F n
    (equalCharacteristicCompletedPrimitiveRootInteger F n)
    (equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n)
    (equalCharacteristicCompletedLubinTateSeries
      (equalCharacteristicCompletedSourceUniformizer u))

/-- States the theorem `equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot_hasEval`. -/
theorem equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot_hasEval
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    PowerSeries.HasEval
      (equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot F u n) := by
  rw [equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot]
  exact equalCharacteristicCompletedEvaluation_hasEval_of_hasSubst F n
    (equalCharacteristicCompletedLubinTateSeries
      (equalCharacteristicCompletedSourceUniformizer u))
    (equalCharacteristicCompletedLubinTateSeries_hasSubst
      (equalCharacteristicCompletedSourceUniformizer u))

/-- The completed theta-intertwining theorem, the second theta identity after analytic evaluation:

`theta^phi(e_(u⁻¹T)(lambda)) = e_T(theta(lambda))`.

The right side is expanded inside the completed level valuation ring. -/
theorem equalCharacteristicTheta_secondIdentity_atCompletedPrimitiveRoot
    (F : LocalField.{u, v} K)
    [CharP K F.residueCharacteristic]
    (u : F.residueField⟦X⟧ˣ) (n : ℕ) :
    equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot F u n)
        (equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot_hasEval
          F u n)
        (equalCharacteristicThetaSeriesFrobenius u) =
      equalCharacteristicThetaAtCompletedPrimitiveRoot F u n ^
          Nat.card F.residueField +
        equalCharacteristicCompletedLevelUniformizerInteger F n *
          equalCharacteristicThetaAtCompletedPrimitiveRoot F u n := by
  let root := equalCharacteristicCompletedPrimitiveRootInteger F n
  let hroot := equalCharacteristicCompletedPrimitiveRootInteger_hasEval F n
  let source := equalCharacteristicCompletedLubinTateSeries
    (equalCharacteristicCompletedSourceUniformizer u)
  let theta := equalCharacteristicThetaSeries u
  let target := equalCharacteristicCompletedLubinTateSeries
    (k := F.residueField) PowerSeries.X
  have hleft := equalCharacteristicCompletedLevelEvaluation_subst F n
    source (equalCharacteristicThetaSeriesFrobenius u)
    (equalCharacteristicCompletedLubinTateSeries_hasSubst
      (equalCharacteristicCompletedSourceUniformizer u))
    hroot
    (equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot_hasEval F u n)
  have hright := equalCharacteristicCompletedLevelEvaluation_subst F n
    theta target (equalCharacteristicThetaSeries_hasSubst u) hroot
    (equalCharacteristicThetaAtCompletedPrimitiveRoot_hasEval F u n)
  have hintertwines := congrArg
    (equalCharacteristicCompletedLevelEvaluation F n root hroot)
    (equalCharacteristicThetaSeries_intertwines u)
  calc
    _ = equalCharacteristicCompletedLevelEvaluation F n root hroot
        (PowerSeries.subst source
          (equalCharacteristicThetaSeriesFrobenius u)) := by
          simpa [equalCharacteristicSourceLubinTateAtCompletedPrimitiveRoot,
            source, root, hroot] using hleft.symm
    _ = equalCharacteristicCompletedLevelEvaluation F n root hroot
        (PowerSeries.subst theta target) := by
          simpa [source, theta, target] using hintertwines
    _ = equalCharacteristicCompletedLevelEvaluation F n
        (equalCharacteristicThetaAtCompletedPrimitiveRoot F u n)
        (equalCharacteristicThetaAtCompletedPrimitiveRoot_hasEval F u n)
        target := by
          simpa [equalCharacteristicThetaAtCompletedPrimitiveRoot,
            theta, root, hroot] using hright
    _ = _ := by
      simp [target, equalCharacteristicCompletedLubinTateSeries,
        equalCharacteristicCompletedLevelUniformizerInteger]

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectLubinTateBracket
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: the standard equal-characteristic Lubin--Tate bracket

In the proof of the completed theta-intertwining theorem the standard Lubin--Tate series is

`e_T(Y) = Y^q + T Y`.

For a unit `u`, this file constructs the endomorphism `[u]` of this standard
Lubin--Tate group.  Its linear coefficient is `u`; the higher additive
coefficients are the unique contracting solutions forced by commutation with
`e_T`.  This is the orientation used in the completed theta-intertwining theorem itself, as opposed to the
normalization `u⁻¹T -> T` used in Corollary the Lubin–Tate endomorphism commutation law.
-/

noncomputable section

open scoped PowerSeries


universe u

namespace LubinTate
namespace EqualCharacteristic

variable {k : Type u} [Field k] [Finite k]

/-- After division by `T`, the contracting coefficient in the recurrence for
the coefficients of the standard bracket `[u]`. -/
noncomputable def equalCharacteristicDirectBracketGamma
    (j : ℕ) : k⟦X⟧ :=
  PowerSeries.X ^ (Nat.card k ^ j - 1)

/-- Positive-index direct bracket gamma terms have zero constant coefficient. -/
theorem equalCharacteristicDirectBracketGamma_constantCoeff
    (j : ℕ) (hj : 0 < j) :
    PowerSeries.coeff 0 (equalCharacteristicDirectBracketGamma (k := k) j) = 0 := by
  have hq : 1 < Nat.card k := Finite.one_lt_card
  have hpow : 0 < Nat.card k ^ j - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hj.ne' hq)
  simp [equalCharacteristicDirectBracketGamma, hpow.ne]

/-- Division of `a-a^q` by the standard prime `T`. -/
noncomputable def equalCharacteristicDirectBracketBeta
    (a : k⟦X⟧) : k⟦X⟧ :=
  equalCharacteristicPowerSeriesTail
    (equalCharacteristicSourceBracketNumerator a)

/-- Additive coefficients of the standard Lubin--Tate endomorphism `[u]`. -/
noncomputable def equalCharacteristicDirectBracketCoefficient
    (u : k⟦X⟧) : ℕ → k⟦X⟧
  | 0 => u
  | j + 1 =>
      contractingFrobeniusEquationSolution (R := k)
        (RingHom.id k)
        (equalCharacteristicDirectBracketGamma (k := k) (j + 1))
        (equalCharacteristicDirectBracketBeta
          (equalCharacteristicDirectBracketCoefficient u j))

omit [Finite k] in
/-- The zeroth direct bracket coefficient is the input power series. -/
@[simp]
theorem equalCharacteristicDirectBracketCoefficient_zero
    (u : k⟦X⟧) :
    equalCharacteristicDirectBracketCoefficient u 0 = u :=
  rfl

/-- Successive direct bracket coefficients satisfy the defining contraction equation. -/
theorem equalCharacteristicDirectBracketCoefficient_succ_equation
    (u : k⟦X⟧) (j : ℕ) :
    equalCharacteristicDirectBracketCoefficient u (j + 1) -
        equalCharacteristicDirectBracketGamma (k := k) (j + 1) *
          equalCharacteristicDirectBracketCoefficient u (j + 1) =
      equalCharacteristicDirectBracketBeta
        (equalCharacteristicDirectBracketCoefficient u j) := by
  rw [equalCharacteristicDirectBracketCoefficient]
  have hgamma := equalCharacteristicDirectBracketGamma_constantCoeff
    (k := k) (j + 1) (Nat.zero_lt_succ j)
  apply (sub_eq_iff_eq_add).2
  simpa using
    (contractingFrobeniusEquationSolution_spec (R := k)
      (RingHom.id k)
      (equalCharacteristicDirectBracketGamma (k := k) (j + 1))
      (equalCharacteristicDirectBracketBeta
        (equalCharacteristicDirectBracketCoefficient u j)) hgamma)

/-- Coefficient comparison equivalent to commutation of `[u]` with
`e_T(Y)=Y^q+TY`. -/
theorem equalCharacteristicDirectBracketCoefficient_succ_comparison
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketCoefficient u (j + 1) =
      equalCharacteristicDirectBracketCoefficient u j -
        equalCharacteristicDirectBracketCoefficient u j ^ Nat.card k := by
  let qj := Nat.card k ^ (j + 1)
  let a := equalCharacteristicDirectBracketCoefficient u (j + 1)
  let b := equalCharacteristicDirectBracketCoefficient u j
  have hqj : 1 ≤ qj :=
    Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne')
  have hXGamma :
      PowerSeries.X *
          equalCharacteristicDirectBracketGamma (k := k) (j + 1) =
        (PowerSeries.X : k⟦X⟧) ^ qj := by
    rw [equalCharacteristicDirectBracketGamma]
    calc
      PowerSeries.X * (PowerSeries.X : k⟦X⟧) ^ (qj - 1) =
          PowerSeries.X ^ ((qj - 1) + 1) := by
            rw [pow_succ']
      _ = PowerSeries.X ^ qj := by rw [Nat.sub_add_cancel hqj]
  have htail :
      PowerSeries.X *
          equalCharacteristicPowerSeriesTail
            (equalCharacteristicSourceBracketNumerator b) =
        equalCharacteristicSourceBracketNumerator b := by
    have hsplit := equalCharacteristicPowerSeries_eq_X_mul_tail_add_C
      (equalCharacteristicSourceBracketNumerator b)
    rw [equalCharacteristicSourceBracketNumerator_constantCoeff] at hsplit
    simpa only [map_zero, add_zero] using hsplit.symm
  have hrec := congrArg
    (fun z : k⟦X⟧ ↦ PowerSeries.X * z)
    (equalCharacteristicDirectBracketCoefficient_succ_equation u j)
  change PowerSeries.X *
      (a - equalCharacteristicDirectBracketGamma (k := k) (j + 1) * a) =
    PowerSeries.X * equalCharacteristicDirectBracketBeta b at hrec
  rw [mul_sub, ← mul_assoc, hXGamma,
    equalCharacteristicDirectBracketBeta, htail] at hrec
  simpa [a, b, qj, equalCharacteristicSourceBracketNumerator] using hrec

/-- The standard Lubin--Tate endomorphism `[u]` over `k[[T]]`. -/
noncomputable def equalCharacteristicDirectBracket
    (u : k⟦X⟧) : (k⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicDirectBracketCoefficient u)

/-- The direct bracket coefficient at `q ^ j` is its `j`th recursive coefficient. -/
@[simp]
theorem equalCharacteristicDirectBracket_coeff_pow
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicDirectBracket u) =
      equalCharacteristicDirectBracketCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k _ j

/-- The direct bracket has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicDirectBracket_constantCoeff
    (u : k⟦X⟧) :
    PowerSeries.constantCoeff (equalCharacteristicDirectBracket u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The direct bracket is valid as a substitution series. -/
theorem equalCharacteristicDirectBracket_hasSubst
    (u : k⟦X⟧) :
    PowerSeries.HasSubst (equalCharacteristicDirectBracket u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicDirectBracket_constantCoeff u)

/-- Coefficients after extension to the completed maximal unramified integer
ring. -/
noncomputable def equalCharacteristicCompletedDirectBracketCoefficient
    (u : k⟦X⟧) (j : ℕ) : (AlgebraicClosure k)⟦X⟧ :=
  PowerSeries.map (algebraMap k (AlgebraicClosure k))
    (equalCharacteristicDirectBracketCoefficient u j)

/-- The standard bracket over the completed maximal unramified integer ring. -/
noncomputable def equalCharacteristicCompletedDirectBracket
    (u : k⟦X⟧) : ((AlgebraicClosure k)⟦X⟧)⟦X⟧ :=
  equalCharacteristicQAdditiveSeries k
    (equalCharacteristicCompletedDirectBracketCoefficient u)

/-- The completed direct bracket records its `j`th coefficient at exponent `q ^ j`. -/
@[simp]
theorem equalCharacteristicCompletedDirectBracket_coeff_pow
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.coeff (Nat.card k ^ j)
        (equalCharacteristicCompletedDirectBracket u) =
      equalCharacteristicCompletedDirectBracketCoefficient u j := by
  exact equalCharacteristicQAdditiveSeries_coeff_pow k _ j

/-- The completed direct bracket has zero constant coefficient. -/
@[simp]
theorem equalCharacteristicCompletedDirectBracket_constantCoeff
    (u : k⟦X⟧) :
    PowerSeries.constantCoeff
        (equalCharacteristicCompletedDirectBracket u) = 0 := by
  exact equalCharacteristicQAdditiveSeries_constantCoeff k _

/-- The completed direct bracket is valid as a substitution series. -/
theorem equalCharacteristicCompletedDirectBracket_hasSubst
    (u : k⟦X⟧) :
    PowerSeries.HasSubst (equalCharacteristicCompletedDirectBracket u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicCompletedDirectBracket_constantCoeff u)

omit [Finite k] in
/-- The zeroth completed direct coefficient is the scalar extension of the input. -/
@[simp]
theorem equalCharacteristicCompletedDirectBracketCoefficient_zero
    (u : k⟦X⟧) :
    equalCharacteristicCompletedDirectBracketCoefficient u 0 =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) u := by
  simp [equalCharacteristicCompletedDirectBracketCoefficient]

/-- Every coefficient of the standard bracket is defined over `k[[T]]`, so
coefficient Frobenius fixes the bracket. -/
theorem equalCharacteristicCompletedDirectBracket_frobenius
    (u : k⟦X⟧) :
    PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (equalCharacteristicCompletedDirectBracket u) =
      equalCharacteristicCompletedDirectBracket u := by
  rw [equalCharacteristicCompletedDirectBracket,
    equalCharacteristicQAdditiveSeries_map]
  congr 1
  funext j
  exact equalCharacteristicPowerSeriesFrobenius_map_algebraMap
    (equalCharacteristicDirectBracketCoefficient u j)

/-- The standard coefficient recurrence after extension to the completed
maximal unramified integer ring. -/
theorem equalCharacteristicCompletedDirectBracketCoefficient_succ_comparison
    (u : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicCompletedDirectBracketCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicCompletedDirectBracketCoefficient u (j + 1) =
      equalCharacteristicCompletedDirectBracketCoefficient u j -
        equalCharacteristicCompletedDirectBracketCoefficient u j ^ Nat.card k := by
  have h := congrArg
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)))
    (equalCharacteristicDirectBracketCoefficient_succ_comparison u j)
  simpa [equalCharacteristicCompletedDirectBracketCoefficient,
    map_sub, map_mul, map_pow] using h

/-- The standard `[u]` commutes with `e_T(Y)=Y^q+TY`. -/
theorem equalCharacteristicCompletedDirectBracket_commutes
    (u : k⟦X⟧) :
    PowerSeries.subst (equalCharacteristicCompletedDirectBracket u)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
      PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicCompletedDirectBracket u) := by
  rw [equalCharacteristicCompletedDirectBracket,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
  congr 1
  funext j
  cases j with
  | zero =>
      simp [equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicLubinTateSubstitutionCoefficient, mul_comm]
  | succ j =>
      rw [equalCharacteristicLubinTatePostcompositionCoefficient,
        equalCharacteristicLubinTateSubstitutionCoefficient]
      have h :=
        equalCharacteristicCompletedDirectBracketCoefficient_succ_comparison
          u j
      linear_combination h

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectThetaIteration
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: iterating the direct second theta identity

For the direct orientation `T → uT`, this file applies coefficient
Frobenius repeatedly to the formal identity
`theta^φ ∘ e_T = e_(uT) ∘ theta`.
-/

noncomputable section

open scoped PowerSeries


namespace LubinTate
namespace EqualCharacteristic

/-- The `i`-fold arithmetic-Frobenius twist of the direct theta series. -/
noncomputable def equalCharacteristicDirectThetaSeriesFrobeniusIterate
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) :
    ℕ → ((AlgebraicClosure k)⟦X⟧)⟦X⟧
  | 0 => equalCharacteristicDirectThetaSeries u
  | i + 1 => PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
      (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)

/-- States the theorem `equalCharacteristicDirectThetaSeriesFrobeniusIterate_zero`. -/
@[simp]
theorem equalCharacteristicDirectThetaSeriesFrobeniusIterate_zero
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaSeriesFrobeniusIterate u 0 =
      equalCharacteristicDirectThetaSeries u :=
  rfl

/-- States the theorem `equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ`. -/
@[simp]
theorem equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) (i : ℕ) :
    equalCharacteristicDirectThetaSeriesFrobeniusIterate u (i + 1) =
      PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i) :=
  rfl

/-- States the theorem `equalCharacteristicDirectThetaSeriesFrobeniusIterate_constantCoeff`. -/
@[simp]
theorem equalCharacteristicDirectThetaSeriesFrobeniusIterate_constantCoeff
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) (i : ℕ) :
    PowerSeries.constantCoeff
      (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i) = 0 := by
  induction i with
  | zero => exact equalCharacteristicDirectThetaSeries_constantCoeff u
  | succ i ih =>
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at ih ⊢
      rw [equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ,
        PowerSeries.coeff_map, ih, map_zero]

/-- States the theorem `equalCharacteristicDirectThetaSeriesFrobeniusIterate_hasSubst`. -/
theorem equalCharacteristicDirectThetaSeriesFrobeniusIterate_hasSubst
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) (i : ℕ) :
    PowerSeries.HasSubst
      (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i) :=
  PowerSeries.HasSubst.of_constantCoeff_zero'
    (equalCharacteristicDirectThetaSeriesFrobeniusIterate_constantCoeff u i)

private theorem equalCharacteristicDirectCompletedTargetUniformizer_frobenius_local0158
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) :
    equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicDirectCompletedTargetUniformizer u) =
      equalCharacteristicDirectCompletedTargetUniformizer u := by
  simp [equalCharacteristicDirectCompletedTargetUniformizer,
    equalCharacteristicPowerSeriesFrobenius_map_algebraMap]

private theorem equalCharacteristicDirectCompletedLubinTateSeries_map_frobenius
    {k : Type*} [Field k] [Finite k]
    (pi : (AlgebraicClosure k)⟦X⟧) :
    PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (equalCharacteristicCompletedLubinTateSeries (k := k) pi) =
      equalCharacteristicCompletedLubinTateSeries (k := k)
        (equalCharacteristicPowerSeriesFrobenius k pi) := by
  simp [equalCharacteristicCompletedLubinTateSeries]

private theorem equalCharacteristicDirectSourceLubinTateSeries_frobenius
    {k : Type*} [Field k] [Finite k] :
    PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
      equalCharacteristicCompletedLubinTateSeries (k := k) PowerSeries.X := by
  rw [equalCharacteristicDirectCompletedLubinTateSeries_map_frobenius,
    equalCharacteristicPowerSeriesFrobenius_X]

private theorem equalCharacteristicDirectTargetLubinTateSeries_frobenius
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) :
    PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) =
      equalCharacteristicCompletedLubinTateSeries (k := k)
        (equalCharacteristicDirectCompletedTargetUniformizer u) := by
  rw [equalCharacteristicDirectCompletedLubinTateSeries_map_frobenius,
    equalCharacteristicDirectCompletedTargetUniformizer_frobenius_local0158]

/-- Every direct Frobenius twist intertwines the next source and target
Lubin--Tate steps. -/
theorem equalCharacteristicDirectThetaSeriesFrobeniusIterate_intertwines
    {k : Type*} [Field k] [Finite k] (u : k⟦X⟧ˣ) (i : ℕ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicDirectThetaSeriesFrobeniusIterate u (i + 1)) =
      PowerSeries.subst
        (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) := by
  induction i with
  | zero =>
      simpa [equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ,
        equalCharacteristicDirectThetaSeriesFrobenius]
        using equalCharacteristicDirectThetaSeries_intertwines u
  | succ i ih =>
      have h := congrArg
        (PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)) ih
      change
        (PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicDirectThetaSeriesFrobeniusIterate
            u (i + 1))).map
              (equalCharacteristicPowerSeriesFrobenius k) =
        (PowerSeries.subst
          (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicDirectCompletedTargetUniformizer u))).map
              (equalCharacteristicPowerSeriesFrobenius k) at h
      rw [PowerSeries.map_subst
          (equalCharacteristicCompletedLubinTateSeries_hasSubst
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)),
        PowerSeries.map_subst
          (equalCharacteristicDirectThetaSeriesFrobeniusIterate_hasSubst
            u i)] at h
      have hsource :
          MvPowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
              (equalCharacteristicCompletedLubinTateSeries (k := k)
                (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
            equalCharacteristicCompletedLubinTateSeries (k := k)
              PowerSeries.X := by
        change PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
            (equalCharacteristicCompletedLubinTateSeries (k := k)
              (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) = _
        exact equalCharacteristicDirectSourceLubinTateSeries_frobenius
      have htwist :
          MvPowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
              (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i) =
            equalCharacteristicDirectThetaSeriesFrobeniusIterate u (i + 1) := by
        change PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
            (equalCharacteristicDirectThetaSeriesFrobeniusIterate u i) = _
        exact
          (equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ u i).symm
      rw [hsource, htwist,
        equalCharacteristicDirectTargetLubinTateSeries_frobenius] at h
      simpa only [← equalCharacteristicDirectThetaSeriesFrobeniusIterate_succ]
        using h

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectThetaFirstIdentity
section








/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/





set_option autoImplicit false

/-!
# First theta identity for the completed change of parameter

For the standard source prime `T` and target prime `uT`, this file proves

`theta^φ = theta ∘ [u]`.

The bracket `[u]` is the independently constructed endomorphism of the
standard Lubin--Tate group from `EqualCharacteristicDirectLubinTateBracket`.
The proof follows the uniqueness argument: both sides have
the same linear coefficient and satisfy the same contracting coefficient
recursion.
-/

noncomputable section

open scoped PowerSeries


universe u

namespace LubinTate
namespace EqualCharacteristic

variable {k : Type u} [Field k] [Finite k]

/-- Coefficients of the formal composite `theta ∘ [u]`. -/
noncomputable def equalCharacteristicDirectThetaAfterBracketCoefficient
    (u : k⟦X⟧ˣ) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicQAdditiveCompositionCoefficient (k := k)
    (equalCharacteristicDirectThetaCoefficient u)
    (equalCharacteristicCompletedDirectBracketCoefficient (u : k⟦X⟧))

/-- The composite `theta ∘ [u]` written as a sparse `q`-additive series. -/
theorem equalCharacteristicDirectThetaSeries_subst_directBracket
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
        (equalCharacteristicDirectThetaSeries u) =
      equalCharacteristicQAdditiveSeries k
        (equalCharacteristicDirectThetaAfterBracketCoefficient u) := by
  exact equalCharacteristicQAdditiveSeries_subst_qAdditiveSeries
    (k := k) (equalCharacteristicDirectThetaCoefficient u)
    (equalCharacteristicCompletedDirectBracketCoefficient (u : k⟦X⟧))

/-- The linear term of `theta ∘ [u]` is `φ(b₀)`. -/
theorem equalCharacteristicDirectThetaAfterBracketCoefficient_zero
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaAfterBracketCoefficient u 0 =
      equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicDirectThetaCoefficient u 0) := by
  have hsemi := equalCharacteristicPowerSeriesFrobenius_semilinearUnit
    (k := k) (u : k⟦X⟧)
      (by
        intro hzero
        have hunit := PowerSeries.isUnit_constantCoeff (u : k⟦X⟧) u.isUnit
        apply hunit.ne_zero
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hzero)
  rw [equalCharacteristicDirectThetaCoefficient_zero]
  simpa [equalCharacteristicDirectThetaAfterBracketCoefficient,
    equalCharacteristicQAdditiveCompositionCoefficient,
    equalCharacteristicCompletedDirectBracketCoefficient] using
    (mul_comm _ (PowerSeries.map (algebraMap k (AlgebraicClosure k))
      (u : k⟦X⟧))).trans hsemi.symm

/-- Since `[u]` is Frobenius-fixed and commutes with `e_T`, the composite
`theta ∘ [u]` satisfies theta's direct Frobenius-intertwining equation. -/
theorem equalCharacteristicDirectThetaSeries_subst_directBracket_intertwines
    (u : k⟦X⟧ˣ) :
    PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
          (PowerSeries.subst
            (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
            (equalCharacteristicDirectThetaSeries u))) =
      PowerSeries.subst
        (PowerSeries.subst
          (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
          (equalCharacteristicDirectThetaSeries u))
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (equalCharacteristicDirectCompletedTargetUniformizer u)) := by
  let H := equalCharacteristicCompletedDirectBracket (u : k⟦X⟧)
  let E := equalCharacteristicCompletedLubinTateSeries (k := k)
    (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let Ebar := equalCharacteristicCompletedLubinTateSeries (k := k)
    (equalCharacteristicDirectCompletedTargetUniformizer u)
  let Theta := equalCharacteristicDirectThetaSeries u
  let ThetaF := equalCharacteristicDirectThetaSeriesFrobenius u
  have hH : PowerSeries.HasSubst H :=
    equalCharacteristicCompletedDirectBracket_hasSubst (u : k⟦X⟧)
  have hE : PowerSeries.HasSubst E :=
    equalCharacteristicCompletedLubinTateSeries_hasSubst
      (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  have hTheta : PowerSeries.HasSubst Theta :=
    equalCharacteristicDirectThetaSeries_hasSubst u
  have hmap :
      PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
          (PowerSeries.subst H Theta) =
        PowerSeries.subst H ThetaF := by
    change (PowerSeries.subst H Theta).map
        (equalCharacteristicPowerSeriesFrobenius k) = _
    rw [PowerSeries.map_subst hH]
    have hHfixed :
        PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k) H = H := by
      simpa only [H] using
        equalCharacteristicCompletedDirectBracket_frobenius (u : k⟦X⟧)
    change MvPowerSeries.map
        (equalCharacteristicPowerSeriesFrobenius k) H = H at hHfixed
    rw [hHfixed]
    rfl
  change PowerSeries.subst E
      (PowerSeries.map (equalCharacteristicPowerSeriesFrobenius k)
        (PowerSeries.subst H Theta)) =
    PowerSeries.subst (PowerSeries.subst H Theta) Ebar
  calc
    _ = PowerSeries.subst E (PowerSeries.subst H ThetaF) := by rw [hmap]
    _ = PowerSeries.subst (PowerSeries.subst E H) ThetaF :=
      PowerSeries.subst_comp_subst_apply hH hE ThetaF
    _ = PowerSeries.subst (PowerSeries.subst H E) ThetaF := by
      rw [equalCharacteristicCompletedDirectBracket_commutes (u : k⟦X⟧)]
    _ = PowerSeries.subst H (PowerSeries.subst E ThetaF) :=
      (PowerSeries.subst_comp_subst_apply hE hH ThetaF).symm
    _ = PowerSeries.subst H (PowerSeries.subst Theta Ebar) := by
      rw [equalCharacteristicDirectThetaSeries_intertwines u]
    _ = PowerSeries.subst (PowerSeries.subst H Theta) Ebar :=
      PowerSeries.subst_comp_subst_apply hTheta hH Ebar

/-- Coefficient form of a direct-orientation Frobenius intertwiner. -/
theorem equalCharacteristicDirectQAdditiveIntertwiner_succ_comparison
    (u : k⟦X⟧ˣ)
    (c : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hintertwines :
      PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicQAdditiveSeries k
            (fun i ↦ equalCharacteristicPowerSeriesFrobenius k (c i))) =
        PowerSeries.subst (equalCharacteristicQAdditiveSeries k c)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (equalCharacteristicDirectCompletedTargetUniformizer u)))
    (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u * c (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) =
      equalCharacteristicPowerSeriesFrobenius k (c j) -
        c j ^ Nat.card k := by
  rw [equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries,
    equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries]
    at hintertwines
  have hcoeff := congrArg
    (PowerSeries.coeff (Nat.card k ^ (j + 1))) hintertwines
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicLubinTateSubstitutionCoefficient,
    equalCharacteristicLubinTatePostcompositionCoefficient] at hcoeff
  linear_combination -hcoeff

/-- Direct-orientation intertwiners with the same linear coefficient are
equal.  At every higher coefficient this is exactly the uniqueness clause of
the contracting Frobenius equation. -/
theorem equalCharacteristicDirectQAdditiveIntertwinerCoefficient_unique
    (u : k⟦X⟧ˣ)
    (c d : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hzero : c 0 = d 0)
    (hc : ∀ j : ℕ,
      equalCharacteristicDirectCompletedTargetUniformizer u * c (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
            equalCharacteristicPowerSeriesFrobenius k (c (j + 1)) =
        equalCharacteristicPowerSeriesFrobenius k (c j) -
          c j ^ Nat.card k)
    (hd : ∀ j : ℕ,
      equalCharacteristicDirectCompletedTargetUniformizer u * d (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
            equalCharacteristicPowerSeriesFrobenius k (d (j + 1)) =
        equalCharacteristicPowerSeriesFrobenius k (d j) -
          d j ^ Nat.card k) :
    c = d := by
  funext j
  induction j with
  | zero => exact hzero
  | succ j ih =>
      have hcj := hc j
      have hdj := hd j
      rw [ih] at hcj
      let delta := c (j + 1) - d (j + 1)
      have hdiff :
          equalCharacteristicDirectCompletedTargetUniformizer u * delta -
              PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
                equalCharacteristicPowerSeriesFrobenius k delta = 0 := by
        dsimp only [delta]
        rw [map_sub]
        linear_combination hcj - hdj
      have hmul :
          equalCharacteristicDirectCompletedTargetUniformizer u *
              (delta - equalCharacteristicDirectThetaGamma u (j + 1) *
                equalCharacteristicPowerSeriesFrobenius k delta) = 0 := by
        rw [mul_sub, ← mul_assoc,
          equalCharacteristicDirectTargetUniformizer_mul_gamma u
            (j + 1) (Nat.zero_lt_succ j)]
        exact hdiff
      have htarget :
          equalCharacteristicDirectCompletedTargetUniformizer u ≠ 0 := by
        rw [equalCharacteristicDirectCompletedTargetUniformizer]
        exact mul_ne_zero
          ((u.isUnit.map
            (PowerSeries.map (algebraMap k (AlgebraicClosure k)))).ne_zero)
          (PowerSeries.X_ne_zero (R := AlgebraicClosure k))
      have hhom :
          delta - equalCharacteristicDirectThetaGamma u (j + 1) *
              equalCharacteristicPowerSeriesFrobenius k delta = 0 := by
        exact mul_left_cancel₀ htarget (by simpa using hmul)
      have hgamma := equalCharacteristicDirectThetaGamma_constantCoeff u
        (j + 1) (Nat.zero_lt_succ j)
      have hunique := existsUnique_contractingFrobeniusEquation
        (equalCharacteristicCoefficientFrobenius k).toRingHom
        (equalCharacteristicDirectThetaGamma u (j + 1)) 0 hgamma
      have hzeroSolution :
          (0 : (AlgebraicClosure k)⟦X⟧) -
              equalCharacteristicDirectThetaGamma u (j + 1) *
                equalCharacteristicPowerSeriesFrobenius k 0 = 0 := by
        simp
      have hdelta : delta = 0 :=
        hunique.unique hhom hzeroSolution
      exact sub_eq_zero.mp (by simpa only [delta] using hdelta)

/-- The target prime `uT` is fixed by arithmetic Frobenius. -/
theorem equalCharacteristicDirectCompletedTargetUniformizer_frobenius
    (u : k⟦X⟧ˣ) :
    equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicDirectCompletedTargetUniformizer u) =
      equalCharacteristicDirectCompletedTargetUniformizer u := by
  rw [equalCharacteristicDirectCompletedTargetUniformizer, map_mul,
    equalCharacteristicPowerSeriesFrobenius_map_algebraMap,
    equalCharacteristicPowerSeriesFrobenius_X]

/-- Applying Frobenius to theta's coefficient comparison gives the recursion
for the coefficients of `theta^φ`. -/
theorem equalCharacteristicDirectThetaFrobeniusCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u (j + 1)) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicPowerSeriesFrobenius k
              (equalCharacteristicDirectThetaCoefficient u (j + 1))) =
      equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u j)) -
        equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaCoefficient u j) ^ Nat.card k := by
  have h := congrArg (equalCharacteristicPowerSeriesFrobenius k)
    (equalCharacteristicDirectThetaCoefficient_succ_comparison u j)
  simpa [map_sub, map_mul, map_pow,
    equalCharacteristicPowerSeriesFrobenius_X,
    equalCharacteristicDirectCompletedTargetUniformizer_frobenius] using h

/-- Coefficients of `theta ∘ [u]` obey the same direct recursion. -/
theorem equalCharacteristicDirectThetaAfterBracketCoefficient_succ_comparison
    (u : k⟦X⟧ˣ) (j : ℕ) :
    equalCharacteristicDirectCompletedTargetUniformizer u *
          equalCharacteristicDirectThetaAfterBracketCoefficient u (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicPowerSeriesFrobenius k
            (equalCharacteristicDirectThetaAfterBracketCoefficient u (j + 1)) =
      equalCharacteristicPowerSeriesFrobenius k
          (equalCharacteristicDirectThetaAfterBracketCoefficient u j) -
        equalCharacteristicDirectThetaAfterBracketCoefficient u j ^ Nat.card k := by
  have hintertwines :=
    equalCharacteristicDirectThetaSeries_subst_directBracket_intertwines u
  rw [equalCharacteristicDirectThetaSeries_subst_directBracket,
    equalCharacteristicQAdditiveSeries_map] at hintertwines
  exact equalCharacteristicDirectQAdditiveIntertwiner_succ_comparison
    u (equalCharacteristicDirectThetaAfterBracketCoefficient u)
      hintertwines j

/-- The completed theta-intertwining theorem, first theta identity in the direct orientation:
`theta^φ = theta ∘ [u]`. -/
theorem equalCharacteristicDirectThetaSeriesFrobenius_eq_subst_directBracket
    (u : k⟦X⟧ˣ) :
    equalCharacteristicDirectThetaSeriesFrobenius u =
      PowerSeries.subst
        (equalCharacteristicCompletedDirectBracket (u : k⟦X⟧))
        (equalCharacteristicDirectThetaSeries u) := by
  have hcoeff :
      (fun j ↦ equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicDirectThetaCoefficient u j)) =
      equalCharacteristicDirectThetaAfterBracketCoefficient u :=
    equalCharacteristicDirectQAdditiveIntertwinerCoefficient_unique u
      (fun j ↦ equalCharacteristicPowerSeriesFrobenius k
        (equalCharacteristicDirectThetaCoefficient u j))
      (equalCharacteristicDirectThetaAfterBracketCoefficient u)
      (equalCharacteristicDirectThetaAfterBracketCoefficient_zero u).symm
      (equalCharacteristicDirectThetaFrobeniusCoefficient_succ_comparison u)
      (equalCharacteristicDirectThetaAfterBracketCoefficient_succ_comparison u)
  rw [equalCharacteristicDirectThetaSeriesFrobenius_eq_qAdditiveSeries,
    equalCharacteristicDirectThetaSeries_subst_directBracket]
  exact congrArg (equalCharacteristicQAdditiveSeries k) hcoeff

end EqualCharacteristic
end LubinTate

end

end

-- Begin source: ClassFieldTheory.LubinTate.EqualCharacteristic.CompletedLevel.DirectLubinTateBracketRecursion
section







/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/




set_option autoImplicit false

/-!
# The completed theta-intertwining theorem: recursion for the standard Lubin--Tate bracket

The standard bracket constructed from its contracting coefficient equations
agrees with the recursive `T`-adic bracket used in the finite Lubin–Tate bracket construction.  At the formal
series level the required identity is

`[a](Y) = a₀ Y + [tail(a)](e_T(Y))`.

This file proves the identity from uniqueness of the commuting `q`-additive
series.  It is the bridge from the formal bracket used in the theta identity
to the finite brackets acting on division points.
-/

noncomputable section

open scoped PowerSeries


universe u

namespace LubinTate
namespace EqualCharacteristic

variable {k : Type u} [Field k] [Finite k]

/-- The scalar-linear summand `a₀Y`, in sparse additive coordinates. -/
noncomputable def equalCharacteristicDirectBracketScalarCoefficient
    (a : k⟦X⟧) : ℕ → (AlgebraicClosure k)⟦X⟧
  | 0 => PowerSeries.C
      (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))
  | _ + 1 => 0

/-- Coefficients of `[tail(a)] ∘ e_T`. -/
noncomputable def equalCharacteristicDirectBracketTailCompositionCoefficient
    (a : k⟦X⟧) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  equalCharacteristicLubinTateSubstitutionCoefficient
    (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
    (equalCharacteristicCompletedDirectBracketCoefficient
      (equalCharacteristicPowerSeriesTail a))

/-- Coefficients of the recursive candidate
`a₀Y + [tail(a)] ∘ e_T`. -/
noncomputable def equalCharacteristicDirectBracketRecursiveCoefficient
    (a : k⟦X⟧) : ℕ → (AlgebraicClosure k)⟦X⟧ :=
  fun j ↦ equalCharacteristicDirectBracketScalarCoefficient a j +
    equalCharacteristicDirectBracketTailCompositionCoefficient a j

private theorem equalCharacteristicDirectBracketScalarSeries_eq
    (a : k⟦X⟧) :
    equalCharacteristicQAdditiveSeries k
        (equalCharacteristicDirectBracketScalarCoefficient a) =
      PowerSeries.C (PowerSeries.C
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))) *
        PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  by_cases hn : IsEqualCharacteristicAdditiveExponent k n
  · obtain ⟨j, rfl⟩ := hn
    rw [equalCharacteristicQAdditiveSeries_coeff_pow,
      PowerSeries.coeff_C_mul]
    cases j with
    | zero =>
        simp [equalCharacteristicDirectBracketScalarCoefficient]
    | succ j =>
        have hpow : Nat.card k ^ (j + 1) ≠ 1 := by
          intro h
          have := natCard_pow_injective k (h.trans (pow_zero _).symm)
          omega
        rw [equalCharacteristicDirectBracketScalarCoefficient]
        rw [PowerSeries.coeff_X, ite_eq_right hpow]
        simp
  · have hne : n ≠ 1 := by
      intro h
      subst n
      exact hn ⟨0, by simp⟩
    rw [equalCharacteristicQAdditiveSeries_coeff_eq_zero k _ n hn,
      PowerSeries.coeff_C_mul]
    rw [PowerSeries.coeff_X, ite_eq_right hne]
    simp

/-- The recursive candidate is the sum of its scalar term and the genuine
formal substitution `[tail(a)] ∘ e_T`. -/
theorem equalCharacteristicDirectBracketRecursiveSeries_eq
    (a : k⟦X⟧) :
    equalCharacteristicQAdditiveSeries k
        (equalCharacteristicDirectBracketRecursiveCoefficient a) =
      PowerSeries.C (PowerSeries.C
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))) *
          PowerSeries.X +
        PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicCompletedDirectBracket
            (equalCharacteristicPowerSeriesTail a)) := by
  change equalCharacteristicQAdditiveSeries k
      (fun j ↦ equalCharacteristicDirectBracketScalarCoefficient a j +
        equalCharacteristicDirectBracketTailCompositionCoefficient a j) = _
  rw [← equalCharacteristicQAdditiveSeries_add,
    equalCharacteristicDirectBracketScalarSeries_eq]
  congr 1
  rw [equalCharacteristicCompletedDirectBracket,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
  rfl

/-- Coefficient recurrence read from commutation with `e_T`. -/
theorem equalCharacteristicDirectQAdditiveEndomorphism_succ_comparison
    (c : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hcommutes :
      PowerSeries.subst (equalCharacteristicQAdditiveSeries k c)
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
        PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicQAdditiveSeries k c))
    (j : ℕ) :
    PowerSeries.X * c (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) * c (j + 1) =
      c j - c j ^ Nat.card k := by
  rw [equalCharacteristicCompletedLubinTateSeries_subst_qAdditiveSeries,
    equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries]
    at hcommutes
  have hcoeff := congrArg
    (PowerSeries.coeff (Nat.card k ^ (j + 1))) hcommutes
  rw [equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicQAdditiveSeries_coeff_pow,
    equalCharacteristicLubinTatePostcompositionCoefficient,
    equalCharacteristicLubinTateSubstitutionCoefficient] at hcoeff
  linear_combination hcoeff

private theorem equalCharacteristicDirectBracketScalarCoefficient_succ_comparison
    (a : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketScalarCoefficient a (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketScalarCoefficient a (j + 1) =
      equalCharacteristicDirectBracketScalarCoefficient a j -
        equalCharacteristicDirectBracketScalarCoefficient a j ^ Nat.card k := by
  let : Fintype k := Fintype.ofFinite k
  cases j with
  | zero =>
      simp [equalCharacteristicDirectBracketScalarCoefficient,
        ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  | succ j => simp [equalCharacteristicDirectBracketScalarCoefficient]

private theorem equalCharacteristicDirectBracketTailCompositionSeries_commutes
    (a : k⟦X⟧) :
    PowerSeries.subst
        (equalCharacteristicQAdditiveSeries k
          (equalCharacteristicDirectBracketTailCompositionCoefficient a))
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)) =
      PowerSeries.subst
        (equalCharacteristicCompletedLubinTateSeries (k := k)
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
        (equalCharacteristicQAdditiveSeries k
          (equalCharacteristicDirectBracketTailCompositionCoefficient a)) := by
  let E := equalCharacteristicCompletedLubinTateSeries (k := k)
    (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  let H := equalCharacteristicCompletedDirectBracket
    (equalCharacteristicPowerSeriesTail a)
  have hE : PowerSeries.HasSubst E :=
    equalCharacteristicCompletedLubinTateSeries_hasSubst
      (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
  have hH : PowerSeries.HasSubst H :=
    equalCharacteristicCompletedDirectBracket_hasSubst
      (equalCharacteristicPowerSeriesTail a)
  have hcomp :
      equalCharacteristicQAdditiveSeries k
          (equalCharacteristicDirectBracketTailCompositionCoefficient a) =
        PowerSeries.subst E H := by
    unfold equalCharacteristicDirectBracketTailCompositionCoefficient
    change equalCharacteristicQAdditiveSeries k
        (equalCharacteristicLubinTateSubstitutionCoefficient
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
          (equalCharacteristicCompletedDirectBracketCoefficient
            (equalCharacteristicPowerSeriesTail a))) =
      PowerSeries.subst E
        (equalCharacteristicQAdditiveSeries k
          (equalCharacteristicCompletedDirectBracketCoefficient
            (equalCharacteristicPowerSeriesTail a)))
    exact (equalCharacteristicQAdditiveSeries_subst_completedLubinTateSeries
      (k := k) (PowerSeries.X : (AlgebraicClosure k)⟦X⟧)
      (equalCharacteristicCompletedDirectBracketCoefficient
        (equalCharacteristicPowerSeriesTail a))).symm
  have hcomm : PowerSeries.subst H E = PowerSeries.subst E H := by
    simpa only [H, E] using
      equalCharacteristicCompletedDirectBracket_commutes
        (equalCharacteristicPowerSeriesTail a)
  rw [hcomp]
  calc
    PowerSeries.subst (PowerSeries.subst E H) E =
        PowerSeries.subst E (PowerSeries.subst H E) :=
      (PowerSeries.subst_comp_subst_apply hH hE E).symm
    _ = PowerSeries.subst E (PowerSeries.subst E H) := by rw [hcomm]

private theorem
    equalCharacteristicDirectBracketTailCompositionCoefficient_succ_comparison
    (a : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1) =
      equalCharacteristicDirectBracketTailCompositionCoefficient a j -
        equalCharacteristicDirectBracketTailCompositionCoefficient a j ^
          Nat.card k :=
  equalCharacteristicDirectQAdditiveEndomorphism_succ_comparison
    (equalCharacteristicDirectBracketTailCompositionCoefficient a)
    (equalCharacteristicDirectBracketTailCompositionSeries_commutes a) j

omit [Finite k] in
private theorem equalCharacteristicDirectBracketRecursiveCoefficient_zero
    (a : k⟦X⟧) :
    equalCharacteristicDirectBracketRecursiveCoefficient a 0 =
      PowerSeries.map (algebraMap k (AlgebraicClosure k)) a := by
  have hsplit := congrArg
    (PowerSeries.map (algebraMap k (AlgebraicClosure k)))
    (equalCharacteristicPowerSeries_eq_X_mul_tail_add_C a)
  simp only [equalCharacteristicDirectBracketRecursiveCoefficient,
    equalCharacteristicDirectBracketScalarCoefficient,
    equalCharacteristicDirectBracketTailCompositionCoefficient,
    equalCharacteristicLubinTateSubstitutionCoefficient,
    equalCharacteristicCompletedDirectBracketCoefficient_zero]
  simpa [map_add, map_mul, mul_comm, add_comm] using hsplit.symm

private theorem
    equalCharacteristicDirectBracketRecursiveCoefficient_succ_comparison
    (a : k⟦X⟧) (j : ℕ) :
    PowerSeries.X *
          equalCharacteristicDirectBracketRecursiveCoefficient a (j + 1) -
        PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
          equalCharacteristicDirectBracketRecursiveCoefficient a (j + 1) =
      equalCharacteristicDirectBracketRecursiveCoefficient a j -
        equalCharacteristicDirectBracketRecursiveCoefficient a j ^ Nat.card k := by
  have hs := equalCharacteristicDirectBracketScalarCoefficient_succ_comparison
    (k := k) a j
  have ht :=
    equalCharacteristicDirectBracketTailCompositionCoefficient_succ_comparison
      (k := k) a j
  change PowerSeries.X *
        (equalCharacteristicDirectBracketScalarCoefficient a (j + 1) +
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1)) -
      PowerSeries.X ^ (Nat.card k ^ (j + 1)) *
        (equalCharacteristicDirectBracketScalarCoefficient a (j + 1) +
          equalCharacteristicDirectBracketTailCompositionCoefficient a (j + 1)) =
    (equalCharacteristicDirectBracketScalarCoefficient a j +
        equalCharacteristicDirectBracketTailCompositionCoefficient a j) -
      (equalCharacteristicDirectBracketScalarCoefficient a j +
        equalCharacteristicDirectBracketTailCompositionCoefficient a j) ^
          Nat.card k
  have hadd :
      (equalCharacteristicDirectBracketScalarCoefficient a j +
          equalCharacteristicDirectBracketTailCompositionCoefficient a j) ^
          Nat.card k =
        equalCharacteristicDirectBracketScalarCoefficient a j ^ Nat.card k +
          equalCharacteristicDirectBracketTailCompositionCoefficient a j ^
            Nat.card k := by
    simpa using add_pow_natCard_pow (k := k)
      (equalCharacteristicDirectBracketScalarCoefficient a j)
      (equalCharacteristicDirectBracketTailCompositionCoefficient a j) 1
  rw [hadd]
  linear_combination hs + ht

/-- Uniqueness of a standard commuting `q`-additive endomorphism from its
linear coefficient. -/
theorem equalCharacteristicCompletedDirectEndomorphismCoefficient_unique
    (c d : ℕ → (AlgebraicClosure k)⟦X⟧)
    (hzero : c 0 = d 0)
    (hc : ∀ j : ℕ,
      PowerSeries.X * c (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) * c (j + 1) =
        c j - c j ^ Nat.card k)
    (hd : ∀ j : ℕ,
      PowerSeries.X * d (j + 1) -
          PowerSeries.X ^ (Nat.card k ^ (j + 1)) * d (j + 1) =
        d j - d j ^ Nat.card k) :
    c = d := by
  funext j
  induction j with
  | zero => exact hzero
  | succ j ih =>
      have hcj := hc j
      have hdj := hd j
      rw [ih] at hcj
      let delta := c (j + 1) - d (j + 1)
      have hdiff :
          PowerSeries.X * delta -
              PowerSeries.X ^ (Nat.card k ^ (j + 1)) * delta = 0 := by
        dsimp only [delta]
        linear_combination hcj - hdj
      let qj := Nat.card k ^ (j + 1)
      change PowerSeries.X * delta - PowerSeries.X ^ qj * delta = 0 at hdiff
      let gamma : (AlgebraicClosure k)⟦X⟧ :=
        PowerSeries.X ^ (qj - 1)
      have hq : 1 ≤ qj :=
        Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ Nat.card_pos.ne')
      have hXGamma : PowerSeries.X * gamma =
          (PowerSeries.X : (AlgebraicClosure k)⟦X⟧) ^ qj := by
        dsimp only [gamma]
        calc
          PowerSeries.X * PowerSeries.X ^ (qj - 1) =
              PowerSeries.X ^ ((qj - 1) + 1) := by rw [pow_succ']
          _ = _ := by rw [Nat.sub_add_cancel hq]
      have hhom : delta - gamma * delta = 0 := by
        apply PowerSeries.X_mul_injective
        change PowerSeries.X * (delta - gamma * delta) = PowerSeries.X * 0
        rw [mul_sub, ← mul_assoc, hXGamma, mul_zero]
        exact hdiff
      have hgamma : PowerSeries.coeff 0 gamma = 0 := by
        have hcard : 1 < Nat.card k := Finite.one_lt_card
        have hpow : 0 < qj - 1 :=
          Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.zero_lt_succ j).ne' hcard)
        simp [gamma, hpow.ne]
      have hunique := existsUnique_contractingFrobeniusEquation
        (RingHom.id (AlgebraicClosure k)) gamma 0 hgamma
      have hdelta : delta = 0 := hunique.unique (by simpa using hhom) (by simp)
      exact sub_eq_zero.mp (by simpa only [delta] using hdelta)

/-- Formal recursive identity for the standard bracket. -/
theorem equalCharacteristicCompletedDirectBracket_recursion
    (a : k⟦X⟧) :
    equalCharacteristicCompletedDirectBracket a =
      PowerSeries.C (PowerSeries.C
          (algebraMap k (AlgebraicClosure k) (PowerSeries.coeff 0 a))) *
          PowerSeries.X +
        PowerSeries.subst
          (equalCharacteristicCompletedLubinTateSeries (k := k)
            (PowerSeries.X : (AlgebraicClosure k)⟦X⟧))
          (equalCharacteristicCompletedDirectBracket
            (equalCharacteristicPowerSeriesTail a)) := by
  have hcoeff :
      equalCharacteristicCompletedDirectBracketCoefficient a =
        equalCharacteristicDirectBracketRecursiveCoefficient a :=
    equalCharacteristicCompletedDirectEndomorphismCoefficient_unique
      (equalCharacteristicCompletedDirectBracketCoefficient a)
      (equalCharacteristicDirectBracketRecursiveCoefficient a)
      (equalCharacteristicDirectBracketRecursiveCoefficient_zero a).symm
      (equalCharacteristicCompletedDirectBracketCoefficient_succ_comparison a)
      (equalCharacteristicDirectBracketRecursiveCoefficient_succ_comparison a)
  rw [equalCharacteristicCompletedDirectBracket,
    ← equalCharacteristicDirectBracketRecursiveSeries_eq]
  exact congrArg (equalCharacteristicQAdditiveSeries k) hcoeff

end EqualCharacteristic
end LubinTate

end

end
