module

public import Batteries.Tactic.OpenPrivate
public import BitGenusAnalyticAnchorData
import all LPPPrimeProductSmall

@[expose] public section

/-! Astra 6.2. Enclosures for the finite part of the prime-product bound. -/
noncomputable section
namespace BitGenusAnalyticAnchor
open scoped BigOperators
open LPPPrimeProduct59 BitGenusAnalyticAnchorData
open private expUpper exp_upper fraction_cast fractionQ_eq from LPPPrimeProductSmall

private theorem mem_primes {x p : ℕ} : p ∈ primes x ↔ p ≤ x ∧ p.Prime := by
  simp [primes, Nat.lt_succ_iff]

private theorem prime_subset {a b : ℕ} (h : a ≤ b) : primes a ⊆ primes b :=
  fun _ hp => mem_primes.mpr ⟨(mem_primes.mp hp).1.trans h, (mem_primes.mp hp).2⟩

private theorem as_block (x : ℕ) : primes x = block 0 x := by
  ext p
  simp only [mem_primes, block, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨⟨hp.pos,hx⟩,hp⟩
  · rintro ⟨⟨_,hx⟩,hp⟩
    exact ⟨hx,hp⟩

private theorem prefix_scale {a b : ℕ} (h : a ≤ b) : scale (primes a) ≤ scale (primes b) := by
  apply scale_le
  apply Finset.prod_le_prod_of_subset_of_one_le' (prime_subset h)
  intro p hp _
  exact (mem_primes.mp hp).2.one_lt.le

private theorem prefix_fraction {a b : ℕ} (h : a ≤ b) : fraction (primes b) ≤ fraction (primes a) := by
  have fp := fraction_pos (primes a) (fun p hp => (mem_primes.mp hp).2)
  unfold fraction at fp ⊢
  rw [← Finset.prod_sdiff (prime_subset h)]
  have hprod : (∏ p ∈ primes b \ primes a, (1-1/(p:ℝ))) ≤ 1 := by
    calc
      _ ≤ ∏ _p ∈ primes b \ primes a, (1:ℝ) := ?_
      _ = 1 := Finset.prod_const_one
    apply Finset.prod_le_prod₀
    · intro p hp
      have hprime := (mem_primes.mp (Finset.mem_sdiff.mp hp).1).2
      have hpos : (0:ℝ) < p := by exact_mod_cast hprime.pos
      have hone : (1:ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
      exact sub_nonneg.mpr ((div_le_one hpos).mpr hone)
    · intro p hp
      have hpos : (0:ℝ) < p := by exact_mod_cast (mem_primes.mp (Finset.mem_sdiff.mp hp).1).2.pos
      exact sub_le_self _ (by positivity)
  exact mul_le_of_le_one_left fp.le hprod

private theorem log_primorial (x : ℕ) :
    (bitSum 0 x:ℝ) * (69/100) ≤ Real.log (max (primorial (primes x):ℝ) 6000) := by
  have hpow : 2^(bitSum 0 x) ≤ primorial (primes x) := by
    rw [bitSum, ← as_block, ← Finset.prod_pow_eq_pow_sum, primorial]
    exact Finset.prod_le_prod' fun p hp => Nat.log2_self_le (mem_primes.mp hp).2.ne_zero
  have hcast : ((2:ℝ)^(bitSum 0 x)) ≤ primorial (primes x) := by exact_mod_cast hpow
  have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^(bitSum 0 x))
    (hcast.trans (le_max_left _ 6000))
  rw [Real.log_pow] at hlog
  have htwo : (69/100:ℝ) ≤ Real.log 2 :=
    (by norm_num : (69/100:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  exact (mul_le_mul_of_nonneg_left htwo (by positivity)).trans hlog

private theorem lower_scale {x : ℕ} {l : ℚ} (h0 : 0 ≤ l) (h1 : l ≤ 128)
    (h : expUpper l ≤ (bitSum 0 x:ℚ)*(69/100)) : (l:ℝ) ≤ scale (primes x) := by
  have hpos : 0 < Real.log (max (primorial (primes x):ℝ) 6000) :=
    Real.log_pos ((by norm_num : (1:ℝ) < 6000).trans_le (le_max_right _ 6000))
  have hcast := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hcast
  exact (Real.le_log_iff_exp_le hpos).mpr ((exp_upper l h0 h1).trans
    (hcast.trans (log_primorial x)))

private theorem round_weight {p : ℕ} (hp : p.Prime) :
    1 / ((p:ℝ)-1) ≤ (weight p:ℝ)/10000000 := by
  have hp1 : 1 < p := hp.one_lt
  have pos : 0 < p - 1 := by omega
  have natBound : 10000000 ≤ weight p * (p-1) := by
    have h := Nat.div_add_mod (10000000 + p - 2) (p - 1)
    have hb := Nat.mod_lt (10000000 + p - 2) pos
    unfold weight
    rw [Nat.mul_comm (p-1)] at h
    omega
  have ppos : 0 < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp1)
  rw [div_le_div_iff₀ ppos (by norm_num : (0:ℝ)<10000000)]
  have hcast : (10000000:ℝ) ≤ (weight p:ℝ) * ((p-1:ℕ):ℝ) := by
    exact_mod_cast natBound
  rw [Nat.cast_sub hp1.le, Nat.cast_one] at hcast
  simpa using hcast

private theorem inverse_block (a b : ℕ) :
    (fraction (block a b))⁻¹ ≤ Real.exp ((weightSum a b:ℝ)/10000000) := by
  unfold fraction weightSum
  push_cast
  rw [← Finset.prod_inv_distrib, Finset.sum_div, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have h1 : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    have ht : (1/(p:ℝ)) ≤ 1 := (div_le_one (by linarith)).mpr h1.le
    exact inv_nonneg.mpr (sub_nonneg.mpr ht)
  · intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have h1 : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have hp1 : (p:ℝ)-1 ≠ 0 := by linarith
    have id : (1-1/(p:ℝ))⁻¹ = 1/((p:ℝ)-1)+1 := by
      field_simp [hp0, hp1] <;> ring
    rw [id]
    exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (round_weight hprime))

def base : ℚ := 160641196252057433216413 / 19992037069097533440000

private theorem inverse_base : (fraction (primes 79))⁻¹ = (base:ℝ) := by
  have hnum : primorial (primes 79) = 3217644767340672907899084554130 := by decide
  have hden : (∏ p ∈ primes 79, (p-1)) = 400440702414394285778534400000 := by decide
  rw [← fraction_cast, fractionQ_eq _ (fun p hp => (mem_primes.mp hp).2.pos), hnum, hden]
  norm_num [base]

private theorem inverse_prefix {b : ℕ} (h : 79 ≤ b) :
    (fraction (primes b))⁻¹ ≤ (base:ℝ) * Real.exp ((weightSum 79 b:ℝ)/10000000) := by
  have split : fraction (primes b) = fraction (primes 79) * fraction (block 79 b) := by
    conv_lhs => rw [as_block b, block_split (Nat.zero_le 79) h]
    rw [as_block 79]
    exact Finset.prod_union (block_disjoint 0 79 b)
  rw [split, mul_inv, inverse_base]
  exact mul_le_mul_of_nonneg_left (inverse_block 79 b) (by norm_num [base])

private theorem upper_inverse {b : ℕ} {w : ℕ} {u : ℚ} (hb : 79 ≤ b)
    (hw : weightSum 79 b = w) (h128 : (w:ℚ)/10000000 ≤ 128)
    (h : base * expUpper ((w:ℚ)/10000000) ≤ u) :
    (fraction (primes b))⁻¹ ≤ (u:ℝ) := by
  have e := exp_upper ((w:ℚ)/10000000) (by positivity) h128
  push_cast at e
  have bound := inverse_prefix hb
  rw [hw] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left e (by norm_num [base])).trans
    (by exact_mod_cast h))

theorem interval {a b x : ℕ} {l u : ℚ} (ha : a ≤ x) (hb : x ≤ b)
    (hl : (l:ℝ) ≤ scale (primes a)) (hu : (fraction (primes b))⁻¹ ≤ (u:ℝ))
    (ul : 0 < u) (ll : 0 ≤ l) (hq : (1/5:ℚ) ≤ (l/u)^2) :
    (1/5:ℝ) ≤ (value (primes x))^2 := by
  have fp := fraction_pos (primes b) (fun p hp => (mem_primes.mp hp).2)
  have up : (0:ℝ) < u := by exact_mod_cast ul
  have frac : 1/(u:ℝ) ≤ fraction (primes b) := by
    apply (div_le_iff₀ up).mpr
    have h : 1 / fraction (primes b) ≤ (u:ℝ) := by simpa only [one_div] using hu
    simpa only [mul_comm] using (div_le_iff₀ fp).mp h
  have hl0 : (0:ℝ) ≤ l := by exact_mod_cast ll
  have hval : (l/u:ℝ) ≤ value (primes x) := by
    rw [div_eq_mul_inv]
    have fracx : (u:ℝ)⁻¹ ≤ fraction (primes x) := by
      simpa [one_div] using (frac.trans (prefix_fraction hb))
    exact mul_le_mul (hl.trans (prefix_scale ha)) fracx (by positivity) (scale_pos _).le
  have hqr := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at hqr
  exact hqr.trans (pow_le_pow_left₀ (div_nonneg hl0 up.le) hval 2)

end BitGenusAnalyticAnchor
