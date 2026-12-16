module

public import ProbeDivisorTuples
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public section

/-! Astra 6.2. Recover the actual ideal factorization from the d rational
norm slots, and inject Minkowski's class representatives into the
bounded ordered tuples. -/

noncomputable section
namespace ProbeIdealCodes
open Finset UniqueFactorizationMonoid ProbeClassAllowance
open scoped Classical BigOperators NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)

structure PrimeSlots (d : ℕ) where
  p : Ideal R → ℕ
  f : Ideal R → ℕ
  slot : Ideal R → Fin d
  prime : ∀ P : Ideal R, Prime P → (p P).Prime
  degreePos : ∀ P : Ideal R, Prime P → 0 < f P
  normPrime : ∀ P : Ideal R, Prime P → Ideal.absNorm P = (p P) ^ (f P)
  distinct : ∀ P Q : Ideal R, Prime P → Prime Q → p P = p Q → slot P = slot Q → P = Q

namespace PrimeSlots
variable {d : ℕ} (D : PrimeSlots (K := K) d)

def code (I : Ideal R) (i : Fin d) : ℕ :=
  ∏ P ∈ (normalizedFactors I).toFinset,
    D.p P ^ (if D.slot P = i then D.f P * (normalizedFactors I).count P else 0)

theorem code_pos (I : Ideal R) (i : Fin d) : 0 < D.code I i := by
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro P hP
  exact pow_ne_zero _ (D.prime P (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP))).ne_zero

theorem code_factorization (I P : Ideal R) (pr : Prime P) :
    (D.code I (D.slot P)).factorization (D.p P) = D.f P * (normalizedFactors I).count P := by
  unfold code
  rw [Nat.factorization_prod]
  · simp only [Finset.sum_apply']
    let s := (normalizedFactors I).toFinset
    have positive (Q) (h : Q ∈ s) : Prime Q := prime_of_normalized_factor Q (Multiset.mem_toFinset.mp h)
    have diff (Q) (h : Q ∈ s) (ne : Q ≠ P) :
        Nat.factorization
          (D.p Q ^ (if D.slot Q = D.slot P then D.f Q * (normalizedFactors I).count Q else 0))
          (D.p P) = 0 := by
      by_cases ss : D.slot Q = D.slot P
      · rw [if_pos ss, (D.prime Q (positive Q h)).factorization_pow]
        exact Finsupp.single_eq_of_ne
          (fun he => ne (D.distinct Q P (positive Q h) pr he.symm ss))
      · simp only [if_neg ss, pow_zero, Nat.factorization_one, Finsupp.zero_apply]
    rw [Finset.sum_eq_single P diff]
    · rw [if_pos rfl, (D.prime P pr).factorization_pow, Finsupp.single_eq_same]
    · intro h
      have zeroCount := Multiset.count_eq_zero.mpr (fun hm => h (Multiset.mem_toFinset.mpr hm))
      simp [zeroCount]
  · intro Q hQ
    exact pow_ne_zero _ (D.prime Q (prime_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ))).ne_zero

private theorem factors_product {I : Ideal R} (nonzero : I ≠ ⊥) : (normalizedFactors I).prod = I :=
  associated_iff_eq.mp (prod_normalizedFactors nonzero)

theorem code_total (I : Ideal R) (nonzero : I ≠ ⊥) : ∏ i, D.code I i = Ideal.absNorm I := by
  unfold code
  rw [prod_comm]
  calc
    _ = ∏ P ∈ (normalizedFactors I).toFinset, (D.p P)^(D.f P * (normalizedFactors I).count P) := by
      apply prod_congr rfl
      intro P _
      have eq := Finset.prod_eq_single (D.slot P)
        (f := fun i : Fin d => D.p P ^ (if D.slot P = i then
          D.f P * (normalizedFactors I).count P else 0)) (s := univ)
        (fun i _ neq => by
          change (D.p P) ^ (if D.slot P = i then D.f P * (normalizedFactors I).count P else 0) = 1
          rw [if_neg neq.symm, pow_zero]) (fun h => (h (mem_univ _)).elim)
      simpa only [if_pos rfl, ite_true] using eq
    _ = ∏ P ∈ (normalizedFactors I).toFinset, (Ideal.absNorm P)^((normalizedFactors I).count P) := by
      apply prod_congr rfl
      intro P hP
      rw [D.normPrime P (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)), pow_mul]
    _ = ((normalizedFactors I).map Ideal.absNorm).prod := (prod_multiset_map_count _ _).symm
    _ = Ideal.absNorm I := by
      rw [← map_multiset_prod, factors_product nonzero]

theorem code_injective {I J : Ideal R} (hnI : I ≠ ⊥) (hnJ : J ≠ ⊥) (eq : D.code I = D.code J) :
    I = J := by
  have mult : normalizedFactors I = normalizedFactors J := by
    apply Multiset.ext.mpr
    intro P
    by_cases pr : Prime P
    · have data := congrArg (fun g : Fin d → ℕ => (g (D.slot P)).factorization (D.p P)) eq
      change (D.code I (D.slot P)).factorization (D.p P) =
        (D.code J (D.slot P)).factorization (D.p P) at data
      rw [D.code_factorization I P pr, D.code_factorization J P pr] at data
      exact Nat.eq_of_mul_eq_mul_left (D.degreePos P pr) data
    · rw [Multiset.count_eq_zero.mpr (fun h => pr (prime_of_normalized_factor P h)),
        Multiset.count_eq_zero.mpr (fun h => pr (prime_of_normalized_factor P h))]
  rw [← factors_product hnI, ← factors_product hnJ, mult]

include D in
theorem class_number_bound (X : ℕ)
    (representatives : ∀ c : ClassGroup R, ∃ I : (Ideal R)⁰,
      ClassGroup.mk0 I = c ∧ Ideal.absNorm (I : Ideal R) ≤ X) :
    NumberField.classNumber K ≤ tupleCount d X := by
  choose I h using representatives
  let toTuple : ClassGroup R ↪ ProbeDivisorTuples.Tuples d X :=
    ⟨fun c => ⟨D.code (I c).val, D.code_pos _, (D.code_total _
      (mem_nonZeroDivisors_iff_ne_zero.mp (I c).property)).trans_le (h c).2⟩, fun c u eq => by
      have eq' := D.code_injective (mem_nonZeroDivisors_iff_ne_zero.mp (I c).property)
        (mem_nonZeroDivisors_iff_ne_zero.mp (I u).property) (congrArg Subtype.val eq)
      exact (h c).1.symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext eq')).trans (h u).1)⟩
  exact ProbeDivisorTuples.class_bound_of_norm_codes toTuple

end PrimeSlots
end ProbeIdealCodes

#print axioms ProbeIdealCodes.PrimeSlots.code_factorization
#print axioms ProbeIdealCodes.PrimeSlots.class_number_bound
