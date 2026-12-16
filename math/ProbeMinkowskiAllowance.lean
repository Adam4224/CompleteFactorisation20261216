module

public import ProbePrimeSlots

@[expose] public section

/-! Astra 6.2. From the actual supported classes and Minkowski class
representatives to the printed prime-mask, harmonic and bit-length allowance. -/

noncomputable section
namespace ProbeMinkowskiAllowance
open Finset NumberField IsDedekindDomain ProbeClassAllowance
open scoped Classical BigOperators NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
local notation "R" => (𝓞 K)
local notation "d" => Module.finrank ℚ K

def support (D : ℕ) : Set (HeightOneSpectrum R) := {v | (D : R) ∈ v.asIdeal}

private def supportEmbedding {D : ℕ} (hD : D ≠ 0) :
    support (K := K) D ↪ (D.primeFactors × Fin d) where
  toFun v := by
    let slots := ProbePrimeSlots.actualSlots (K := K)
    let P := v.val.asIdeal
    have pr : Prime P := Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime
    have pDiv := ProbePrimeSlots.rational_dvd_of_mem P D v.property
    exact (⟨slots.p P, Nat.mem_primeFactors.mpr ⟨slots.prime P pr, pDiv, hD⟩⟩, slots.slot P)
  inj' v w eq := by
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    let slots := ProbePrimeSlots.actualSlots (K := K)
    exact slots.distinct v.val.asIdeal w.val.asIdeal
      (Ideal.prime_of_isPrime v.val.ne_bot v.val.isPrime)
      (Ideal.prime_of_isPrime w.val.ne_bot w.val.isPrime)
      (congrArg (fun z => z.1.val) eq) (congrArg Prod.snd eq)

private theorem finiteSupport {D : ℕ} (hD : D ≠ 0) : Finite (support (K := K) D) :=
  Finite.of_injective _ (supportEmbedding (K := K) hD).injective

private theorem two_pow_prime_factors {D : ℕ} (hD : D ≠ 0) : 2^D.primeFactors.card ≤ D := by
  have eq : (∏ p ∈ D.primeFactors, p ^ D.factorization p) = D := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hD
  calc
    _ = ∏ _ ∈ D.primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ p ∈ D.primeFactors, p ^ D.factorization p := by
      apply prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have fpos := Nat.Prime.factorization_pos_of_dvd prime hD dvd
      have pp := Nat.pow_le_pow_right (zero_lt_one.trans_le prime.one_lt.le) (Nat.succ_le_iff.mpr fpos)
      rw [pow_one] at pp
      exact prime.two_le.trans pp
    _ = D := eq

theorem support_power {D : ℕ} (hD : D ≠ 0) :
    2^Nat.card (support (K := K) D) ≤ D^d := by
  letI : Finite (support (K := K) D) := finiteSupport hD
  letI : Fintype (support (K := K) D) := Fintype.ofFinite _
  have h := Fintype.card_le_of_embedding (supportEmbedding (K := K) hD)
  have c : Nat.card (support (K := K) D) ≤ D.primeFactors.card * d := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using h
  calc
    _ ≤ 2^(D.primeFactors.card*d) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) c
    _ = (2^D.primeFactors.card)^d := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_prime_factors hD) _

private theorem rank_bound : NumberField.Units.rank K+1 ≤ d := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  have n : 0 < d := Module.finrank_pos
  rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

private theorem factorial_half (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) / (n : ℝ)^n ≤ 1 / (2 : ℝ)^(n/2) := by
  let m := n/2
  have mn : m ≤ n := Nat.div_le_self _ _
  have mhalf : (m : ℝ) ≤ (n : ℝ)/2 :=
    Nat.cast_div_le
  have eq : (n.factorial : ℝ) = ∏ i ∈ range n, ((i+1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod, prod_range_add_one_eq_factorial]
  have f : (n.factorial : ℝ) ≤ ((n : ℝ)/2)^m * (n : ℝ)^(n-m) := by
    have split := prod_range_add (f := fun i => ((i+1 : ℕ) : ℝ)) m (n-m)
    rw [Nat.add_sub_of_le mn] at split
    rw [eq, split]
    apply mul_le_mul
    · calc
        _ ≤ ∏ _ ∈ range m, (n : ℝ)/2 := by
          apply prod_le_prod₀
          · intro i _
            positivity
          · intro i hi
            have hi' : ((i+1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast mem_range.mp hi
            exact hi'.trans mhalf
        _ = _ := by simp [div_pow]
    · calc
        _ ≤ ∏ _ ∈ range (n-m), (n : ℝ) := by
          apply prod_le_prod₀
          · intro i _
            positivity
          · intro i hi
            have hi' : m+i+1 ≤ n := by have q := mem_range.mp hi; omega
            exact_mod_cast hi'
        _ = _ := by simp
    · positivity
    · positivity
  apply (div_le_iff₀ (show (0 : ℝ) < (n : ℝ)^n by positivity)).mpr
  have e : ((n : ℝ)/2)^m * (n : ℝ)^(n-m) = (1 / (2 : ℝ)^m) * (n : ℝ)^n := by
    rw [div_pow, div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le mn, one_div, div_eq_mul_inv, mul_comm]
  exact f.trans_eq e

theorem minkowski_prefactor :
    (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      (((d).factorial : ℝ) / (d : ℝ)^d) ≤ 1 := by
  have dpos : 0 < d := Module.finrank_pos
  have sig := InfinitePlace.card_add_two_mul_card_eq_rank K
  have c : InfinitePlace.nrComplexPlaces K ≤ d/2 := by omega
  have bound : (4/Real.pi)^InfinitePlace.nrComplexPlaces K ≤ (2 : ℝ)^(d/2) := by
    calc
      _ ≤ (2 : ℝ)^InfinitePlace.nrComplexPlaces K := by
        apply pow_le_pow_left₀ (by positivity)
        apply (div_le_iff₀ Real.pi_pos).mpr
        linarith [Real.two_le_pi]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) c
  have f := factorial_half d dpos
  calc
    _ ≤ (2 : ℝ)^(d/2) * (1 / (2 : ℝ)^(d/2)) :=
      mul_le_mul bound f (by positivity) (by positivity)
    _ = _ := by field_simp

theorem class_number_tuple_count (X : ℕ) (xDisc : Real.sqrt |(NumberField.discr K : ℝ)| ≤ X) :
    NumberField.classNumber K ≤ tupleCount d X := by
  apply (ProbePrimeSlots.actualSlots (K := K)).class_number_bound
  intro c
  obtain ⟨I, hI, bound⟩ := NumberField.exists_ideal_in_class_of_norm_le c
  refine ⟨I, hI, ?_⟩
  have hReal := (mul_le_of_le_one_left (Real.sqrt_nonneg |(NumberField.discr K : ℝ)|)
    (minkowski_prefactor (K := K))).trans xDisc
  exact Nat.cast_le.mp (bound.trans (by simpa only [mul_assoc] using hReal))

theorem printed_class_bound (D X : ℕ) (hD : D ≠ 0) (hX : 0 < X) (degree : 2 ≤ d)
    (xDisc : Real.sqrt |(NumberField.discr K : ℝ)| ≤ X) :
    Nat.card (@selmerGroup R _ _ K _ _ _ (support (K := K) D) 2) ≤
      2^d * D^d * X * (1+bits X)^(d-1) := by
  letI : Finite (support (K := K) D) := finiteSupport hD
  exact printed_allowance (support (K := K) D) d D X degree hX rank_bound
    (support_power hD) (class_number_tuple_count X xDisc)

private theorem supported_count_le_tuple_count (D X : ℕ) (hD : D ≠ 0)
    (xDisc : Real.sqrt |(NumberField.discr K : ℝ)| ≤ X) :
    Nat.card (@selmerGroup R _ _ K _ _ _ (support (K := K) D) 2) ≤
      (2^d * D^d) * tupleCount d X := by
  letI : Finite (support (K := K) D) := finiteSupport hD
  apply (ProbeClassCount.supported_card_bound (support (K := K) D)).trans
  rw [Nat.add_assoc, pow_add]
  apply Nat.mul_le_mul _ (class_number_tuple_count X xDisc)
  rw [Nat.mul_comm (2^d) (D^d)]
  exact Nat.mul_le_mul (support_power hD) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) rank_bound)

theorem printed_real_bound (D X : ℕ) (hD : D ≠ 0) (hX : 0 < X) (degree : 1 ≤ d)
    (xDisc : Real.sqrt |(NumberField.discr K : ℝ)| ≤ X) :
    (Nat.card (@selmerGroup R _ _ K _ _ _ (support (K := K) D) 2) : ℝ) ≤
      (2 : ℝ)^d * (D : ℝ)^d * X * (1+Real.log X)^(d-1) := by
  have h := harmonic_tuple_bound (d-1) X hX
  have eq : d-1+1=d := by omega
  rw [eq] at h
  have hn := supported_count_le_tuple_count D X hD xDisc
  calc
    _ ≤ ((2 : ℝ)^d * (D : ℝ)^d) * (tupleCount d X : ℝ) := by exact_mod_cast hn
    _ ≤ _ := by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ)^d * (D : ℝ)^d)

theorem printed_class_bound_strict (D X : ℕ) (hD : D ≠ 0) (hX : 0 < X) (degree : 2 ≤ d)
    (xDisc : Real.sqrt |(NumberField.discr K : ℝ)| ≤ X) :
    Nat.card (@selmerGroup R _ _ K _ _ _ (support (K := K) D) 2) <
      2^d * D^d * X * (1+bits X)^(d-1) := by
  have p : 0 < d-1 := by omega
  have h := tuple_count_lt_printed (d-1) X p hX
  have eq : d-1+1=d := by omega
  rw [eq] at h
  have h' : tupleCount d X < X * (1+bits X)^(d-1) := by exact_mod_cast h
  apply (supported_count_le_tuple_count D X hD xDisc).trans_lt
  simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_left h'
    (Nat.mul_pos (pow_pos (by decide : 0 < (2 : ℕ)) _) (pow_pos (Nat.pos_of_ne_zero hD) _))

end ProbeMinkowskiAllowance

#print axioms ProbeMinkowskiAllowance.support_power
#print axioms ProbeMinkowskiAllowance.printed_class_bound
#print axioms ProbeMinkowskiAllowance.printed_real_bound
#print axioms ProbeMinkowskiAllowance.printed_class_bound_strict
