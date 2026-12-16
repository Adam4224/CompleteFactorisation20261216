module

public import KalaiOuterAcceptance
public import KalaiAcceptance
public import KalaiVisitMean
public import KalaiVisitLaw

@[expose] public section

/-! Astra 6.2. Count the factor work, root indices, and binary blocks
used by the actual proposal. Primitive arithmetic prices remain explicit. -/

noncomputable section
namespace KalaiSamplerCost
open Finset KalaiClassLaw KalaiDyadicProposal
open scoped Classical BigOperators

private theorem reciprocal_bound (M : ℕ) (hM : 0 < M) :
    (KalaiProductLaw.constant M)⁻¹ ≤ Real.exp 4 * (1 + Real.log (M : ℝ)) := by
  by_cases h : 4 ≤ M
  · exact KalaiAcceptance.trials M h
  have hexp := Real.add_one_le_exp (4 : ℝ)
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM)
  have hu : (4 : ℝ) ≤ Real.exp 4 * (1 + Real.log (M : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + Real.log M by linarith)
      (Real.exp_pos 4).le
    linarith only [hexp, hh]
  apply le_trans ?_ hu
  interval_cases M <;> norm_num [KalaiProductLaw.constant, Nat.not_prime_one, Nat.prime_two, Nat.prime_three]

private theorem harmonic_bound (M : ℕ) (hM : 0 < M) :
    1 + (harmonic (M - 1) : ℝ) ≤ 2 + Real.log (M : ℝ) := by
  by_cases h : M = 1
  · simp [h]
  have hp : 0 < M - 1 := by omega
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (Nat.sub_le M 1))
  have hb := harmonic_le_one_add_log (M - 1)
  linarith only [hlog, hb]

def factorChoices (M : ℕ) : ℝ :=
  (∑' t, KalaiVisitMean.cappedSurvival t M 1 M) / KalaiProductLaw.constant M

theorem factor_choices_nonneg (M : ℕ) : 0 ≤ factorChoices M :=
  div_nonneg (tsum_nonneg (fun t => (KalaiVisitMean.capped_bound t M 1 M).1))
    (KalaiProductLaw.constantBounds M).1.le

theorem factor_choices (M : ℕ) (hM : 0 < M) :
    factorChoices M ≤ Real.exp 4 * (1 + Real.log (M : ℝ)) * (2 + Real.log (M : ℝ)) := by
  unfold factorChoices
  apply (KalaiVisitMean.expected_retry_draws M hM).2.trans
  rw [div_eq_mul_inv, mul_comm]
  have hnon : 0 ≤ 1 + (harmonic (M - 1) : ℝ) := KalaiWork.pos M
  exact mul_le_mul (reciprocal_bound M hM) (harmonic_bound M hM) hnon
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM); positivity)

theorem factor_choices_bits (M k : ℕ) (hM : 0 < M) (hm : M ≤ 2 ^ k) :
    factorChoices M ≤ Real.exp 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hm)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have htwo : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogK : Real.log (M : ℝ) ≤ k :=
    hlog.trans (by simpa using mul_le_mul_of_nonneg_left htwo hk)
  apply (factor_choices M hM).trans
  have h1 : 1 + Real.log (M : ℝ) ≤ (k : ℝ) + 1 := by linarith only [hlogK]
  have h2 : 2 + Real.log (M : ℝ) ≤ (k : ℝ) + 2 := by linarith only [hlogK]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 4).le) h2
    (by positivity) (by positivity)

/-- A dyadic lower-tail rejection multiplies the cost of the completed
factored draw by at most two. -/
theorem dyadic_retry_factor (i : ℕ) :
    ((bandUpper i : ℝ) / ((band i).card : ℝ)) ≤ 2 := by
  rw [band_card, Nat.cast_pow, Nat.cast_ofNat]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ i)).mpr
  have h : bandUpper i ≤ 2 ^ (i + 1) := Nat.sub_le _ _
  have h' : (bandUpper i : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by exact_mod_cast h
  simpa only [pow_succ', one_mul] using h'

theorem factor_inputs {K a : ℕ} (x : Proposal K a) :
    bandUpper x.i ≤ 2 ^ (K + 1) ∧ bandUpper x.j ≤ 2 ^ (K + 1) ∧
      2 ^ (K - 2 * x.i - x.j) ≤ 2 ^ (K + 1) := by
  have h := x.budget
  have hi : x.i + 1 ≤ K + 1 := by omega
  have hj : x.j + 1 ≤ K + 1 := by omega
  have hv : K - 2 * x.i - x.j ≤ K + 1 := by omega
  exact ⟨(Nat.sub_le _ _).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hi),
    (Nat.sub_le _ _).trans ((Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hj),
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mpr hv⟩

theorem indexed_factor_choices {K a : ℕ} (x : Proposal K a) :
    ((bandUpper x.i : ℝ) / ((band x.i).card : ℝ)) * factorChoices (bandUpper x.i) +
      ((bandUpper x.j : ℝ) / ((band x.j).card : ℝ)) * factorChoices (bandUpper x.j) +
      factorChoices (2 ^ (K - 2 * x.i - x.j)) ≤
      5 * (Real.exp 4 * ((K : ℝ) + 2) * ((K : ℝ) + 3)) := by
  have hs (i : ℕ) : 0 < bandUpper i := by
    unfold bandUpper
    rw [pow_succ]
    have h : (0 : ℕ) < 2 ^ i := by positivity
    omega
  let C := Real.exp 4 * ((K : ℝ) + 2) * ((K : ℝ) + 3)
  obtain ⟨bi, bj, bv⟩ := factor_inputs x
  have hi : factorChoices (bandUpper x.i) ≤ C := by
    have h := factor_choices_bits _ _ (hs x.i) bi
    norm_num [C, Nat.cast_add_one, add_assoc] at h ⊢
    exact h
  have hj : factorChoices (bandUpper x.j) ≤ C := by
    have h := factor_choices_bits _ _ (hs x.j) bj
    norm_num [C, Nat.cast_add_one, add_assoc] at h ⊢
    exact h
  have hv : factorChoices (2 ^ (K - 2 * x.i - x.j)) ≤ C := by
    have h := factor_choices_bits _ _ (by positivity) bv
    norm_num [C, Nat.cast_add_one, add_assoc] at h ⊢
    exact h
  have hui := mul_le_mul (dyadic_retry_factor x.i) hi (factor_choices_nonneg _) (by norm_num)
  have huj := mul_le_mul (dyadic_retry_factor x.j) hj (factor_choices_nonneg _) (by norm_num)
  change _ ≤ 5 * C
  linarith only [hui, huj, hv]

/-- The factor list already carried by a proposal suffices. Its length,
including repetitions, is at most k when its product is at most 2^k. -/
theorem factor_list_size {a k : ℕ} (xs : List ℕ)
    (hm : xs.prod = a) (hp : ∀ p ∈ xs, p.Prime) (ha : a ≤ 2 ^ k) :
    xs.length ≤ k := by
  have hprod : 2 ^ xs.length ≤ xs.prod := by
    clear hm ha
    induction xs with
    | nil => simp
    | cons p ps ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul ((hp p (by simp)).two_le)
        (ih (fun q hq => hp q (by simp [hq])))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ((hm ▸ hprod).trans ha)

theorem root_index_bits {D : ℤ} {a k : ℕ} (ha : 0 < a) (hb : a ≤ 2 ^ k) :
    Nat.clog 2 (KalaiRootCRT.count D a) ≤ k := by
  letI : NeZero a := ⟨ha.ne'⟩
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr
  apply le_trans ?_ hb
  have h := Fintype.card_le_of_injective (Subtype.val : KalaiRootCRT.ModularRoot D a → ZMod a)
    Subtype.val_injective
  rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod] at h

theorem weight_upper (a : ℕ) (ha : 0 < a) :
    KalaiDyadicProposal.multiplicity a ≤ a ^ 4 := by
  letI : Fintype (Decomposition a) := Fintype.ofEquiv (indexed a) (decomposition_indices a).symm
  have bound (x : Decomposition a) : x.d ≤ a ∧ x.u ≤ a ∧ x.v ≤ a := by
    have hd : x.d ∣ a := (congrArg (fun n => x.d ∣ n) x.product).mp
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))
    have hu : x.u ∣ a := (congrArg (fun n => x.u ∣ n) x.product).mp
      ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    have hv : x.v ∣ a := (congrArg (fun n => x.v ∣ n) x.product).mp (dvd_mul_left _ _)
    exact ⟨Nat.le_of_dvd ha hd, Nat.le_of_dvd ha hu, Nat.le_of_dvd ha hv⟩
  let f (x : Decomposition a) : Fin a × Fin a × Fin a × Fin a :=
    ⟨⟨x.d - 1, by have := x.hd; have := (bound x).1; omega⟩,
      ⟨x.u - 1, by have := x.hu; have := (bound x).2.1; omega⟩,
      ⟨x.v - 1, by have := x.hv; have := (bound x).2.2; omega⟩,
      ⟨x.b - 1, by have := x.hb; have := x.bd.trans (bound x).1; omega⟩⟩
  have hi : Function.Injective f := by
    intro x y h
    have hd := congrArg (fun z : Fin a × Fin a × Fin a × Fin a => z.1.val) h
    have hu := congrArg (fun z : Fin a × Fin a × Fin a × Fin a => z.2.1.val) h
    have hv := congrArg (fun z : Fin a × Fin a × Fin a × Fin a => z.2.2.1.val) h
    have hb := congrArg (fun z : Fin a × Fin a × Fin a × Fin a => z.2.2.2.val) h
    apply Decomposition.ext
    · change x.d - 1 = y.d - 1 at hd; have := x.hd; have := y.hd; omega
    · change x.u - 1 = y.u - 1 at hu; have := x.hu; have := y.hu; omega
    · change x.v - 1 = y.v - 1 at hv; have := x.hv; have := y.hv; omega
    · change x.b - 1 = y.b - 1 at hb; have := x.hb; have := y.hb; omega
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_congr (decomposition_indices a), multiplicity_eq_card] at h
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans_eq (by ring)

theorem coin_bits {a k : ℕ} (ha : 0 < a) (h : a ≤ 2 ^ k) :
    Nat.clog 2 (4 * KalaiDyadicProposal.multiplicity a) ≤ 4 * k + 2 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < (2 : ℕ))).mpr
  have hW := (weight_upper a ha).trans (Nat.pow_le_pow_left h 4)
  have hu := Nat.mul_le_mul_left 4 hW
  rw [pow_add]
  change 4 * KalaiDyadicProposal.multiplicity a ≤ 2 ^ (4 * k) * 4
  rw [mul_comm (2 ^ (4 * k)) 4]
  simpa only [← pow_mul'] using hu

def meanBinaryBits (t : ℕ) : ℝ :=
  ((KalaiExactCoin.block t : ℝ) / (t : ℝ)) * (Nat.clog 2 t : ℝ)

theorem binary_bits (t : ℕ) (ht : 0 < t) :
    HasSum (fun n : ℕ => KalaiExactCoin.reject t ^ n * (Nat.clog 2 t : ℝ)) (meanBinaryBits t) ∧
      meanBinaryBits t ≤ 2 * (Nat.clog 2 t : ℝ) := by
  obtain ⟨h, hb⟩ := KalaiExactCoin.mean_blocks t ht
  exact ⟨h.mul_right _, mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg _)⟩

theorem thinning_mean_bits {a k : ℕ} (ha : 0 < a) (h : a ≤ 2 ^ k) :
    meanBinaryBits (4 * KalaiDyadicProposal.multiplicity a) ≤ 8 * (k : ℝ) + 4 := by
  have ht : 0 < 4 * KalaiDyadicProposal.multiplicity a :=
    Nat.mul_pos (by decide) (KalaiRootBound.weight_pos ha)
  have hc := coin_bits ha h
  apply (binary_bits _ ht).2.trans
  have hr : (Nat.clog 2 (4 * KalaiDyadicProposal.multiplicity a) : ℝ) ≤
      4 * (k : ℝ) + 2 := by exact_mod_cast hc
  linarith only [hr]

/-- One independent local index draw per prime-power block, with no
enumeration of the cross product of its possible choices. -/
theorem local_index_mean_bits {ι : Type*} [Fintype ι] (D : ℤ) (k : ℕ) (m : ι → ℕ)
    (hk : Fintype.card ι ≤ k) (hm : ∀ i, 0 < m i ∧ m i ≤ 2 ^ k)
    (hs : ∀ i, 0 < KalaiRootCRT.count D (m i)) :
    (∑ i, meanBinaryBits (KalaiRootCRT.count D (m i))) ≤ 2 * (k : ℝ) ^ 2 := by
  have hc (i : ι) : meanBinaryBits (KalaiRootCRT.count D (m i)) ≤ 2 * (k : ℝ) := by
    apply (binary_bits _ (hs i)).2.trans
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (root_index_bits (hm i).1 (hm i).2)) (by norm_num)
  apply (sum_le_sum (fun i _ => hc i)).trans
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hprod := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk : (Fintype.card ι : ℝ) ≤ k)
    (show 0 ≤ 2 * (k : ℝ) by positivity)
  exact hprod.trans_eq (by ring)

theorem actual_local_index_mean_bits (D : ℤ) (a k : ℕ) (ha : 0 < a) (hb : a ≤ 2 ^ k)
    (hs : 0 < KalaiRootCRT.count D a) :
    (∑ p ∈ a.primeFactors, meanBinaryBits (KalaiRootCRT.count D (p ^ a.factorization p))) ≤
      2 * (k : ℝ) ^ 2 := by
  have hlength := factor_list_size a.primeFactorsList (Nat.prod_primeFactorsList ha.ne')
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp) hb
  have hcard : a.primeFactors.card ≤ k := by
    rw [← Nat.toFinset_factors]
    exact (List.toFinset_card_le _).trans hlength
  have hprod := Nat.prod_factorization_pow_eq_self ha.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
  have hn : ∏ p ∈ a.primeFactors, KalaiRootCRT.count D (p ^ a.factorization p) ≠ 0 := by
    rw [← KalaiRootCRT.count_prime_powers D a ha]
    exact hs.ne'
  have hterm (p : ℕ) (hp : p ∈ a.primeFactors) :
      meanBinaryBits (KalaiRootCRT.count D (p ^ a.factorization p)) ≤ 2 * (k : ℝ) := by
    have hp0 : 0 < p ^ a.factorization p :=
      pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    have hdiv : p ^ a.factorization p ∣ a :=
      (congrArg (fun n => p ^ a.factorization p ∣ n) hprod).mp
        (Finset.dvd_prod_of_mem (fun p => p ^ a.factorization p) hp)
    have hpK := (Nat.le_of_dvd ha hdiv).trans hb
    have hsp := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mp hn p hp)
    exact (binary_bits _ hsp).2.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (root_index_bits hp0 hpK)) (by norm_num))
  apply (sum_le_sum hterm).trans
  rw [sum_const, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (a.primeFactors.card : ℝ) ≤ k)
    (show 0 ≤ 2 * (k : ℝ) by positivity)
  exact hmul.trans_eq (by ring)

/-- Account for the full bit budget of the extra rejections. The first
term charges all primality tests and product updates to the chain
choices, including a terminal thinning coin. The second charges local
root arithmetic and CRT to each prime-power block. -/
def proposalBudget (k : ℕ) (primeStep rootCRT overhead : ℝ) : ℝ :=
  5 * (Real.exp 4 * ((k : ℝ) + 2) * ((k : ℝ) + 3)) *
    (primeStep + 4 * ((k : ℝ) + 1)) +
  (k : ℝ) * rootCRT + 2 * (k : ℝ) ^ 2 + (8 * (k : ℝ) + 4) + overhead

/-- A fresh retry incurs the unconditional mean price, including when
the cost of that proposal is correlated with its own success. -/
theorem outer_repeat_cost (P cost : ℝ) (hp : 0 < P) (hP : P ≤ 1) :
    HasSum (fun n : ℕ => (1 - P) ^ n * cost) (cost / P) := by
  have h := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hP)
    (sub_lt_self 1 hp)).mul_right cost
  rw [sub_sub_cancel, mul_comm] at h
  simpa only [div_eq_mul_inv] using h

theorem eventually_completed_cost (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (cost : ℕ → ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, Odd N → 0 ≤ cost N →
      cost N / proposalSuccess (KalaiOuterAcceptance.scale N) (KalaiOuterAcceptance.scale_covers N) ≤
        448 * ((KalaiOuterAcceptance.scale N : ℝ) + 1) ^ 3 * cost N := by
  filter_upwards [KalaiOuterAcceptance.eventually_acceptance_poly rh grh] with N h ho hc
  let k := KalaiOuterAcceptance.scale N
  let P := proposalSuccess k (KalaiOuterAcceptance.scale_covers N)
  have hden : 0 < 448 * ((k : ℝ) + 1) ^ 3 := by positivity
  have hb := one_div_le_one_div_of_le (one_div_pos.mpr hden) (h ho)
  rw [one_div_one_div] at hb
  change cost N / P ≤ _
  rw [div_eq_mul_one_div, mul_comm (cost N)]
  exact mul_le_mul_of_nonneg_right hb hc

end KalaiSamplerCost

#print axioms KalaiSamplerCost.factor_choices_bits
#print axioms KalaiSamplerCost.indexed_factor_choices
#print axioms KalaiSamplerCost.factor_list_size
#print axioms KalaiSamplerCost.root_index_bits
#print axioms KalaiSamplerCost.coin_bits
#print axioms KalaiSamplerCost.local_index_mean_bits
#print axioms KalaiSamplerCost.actual_local_index_mean_bits
#print axioms KalaiSamplerCost.outer_repeat_cost
#print axioms KalaiSamplerCost.eventually_completed_cost
