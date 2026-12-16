module

public import BitGenusAnalyticAbel
public import BitGenusAnalyticTheta
public import LPPPrimeProductComplete

@[expose] public section

/-! Astra 6.2. The elementary estimates reduce the conductor product
inequality to a finite interval and one product at its endpoint. -/

noncomputable section
namespace BitGenusAnalyticAnchored

open LPPPrimeProduct59 LPPActualConductorSharp
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private theorem scalar_half : Real.exp (1/2:ℝ) ≤ 33/20 := by
  have h := Real.exp_bound' (x:=1/2) (by norm_num) (by norm_num) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith only [h]

private theorem scalar_58 : Real.exp (29/50:ℝ) ≤ 179/100 := by
  have h := Real.exp_bound' (x:=29/50) (by norm_num) (by norm_num) (n:=8) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith only [h]

private theorem log_N : (23/2:ℝ) ≤ Real.log 100000 := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  rw [show (23/2:ℝ) = (11:ℕ)*(1:ℝ) + 1/2 by norm_num, Real.exp_add, Real.exp_nat_mul]
  have pow := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 11
  calc
    _ ≤ (2.7182818286:ℝ)^11 * (33/20) :=
      mul_le_mul pow scalar_half (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by norm_num

private theorem log_theta_N : (529/50:ℝ) ≤ Real.log 40000 := by
  apply (Real.le_log_iff_exp_le (by norm_num)).mpr
  rw [show (529/50:ℝ) = (10:ℕ)*(1:ℝ) + 29/50 by norm_num, Real.exp_add, Real.exp_nat_mul]
  have pow := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10
  calc
    _ ≤ (2.7182818286:ℝ)^10 * (179/100) :=
      mul_le_mul pow scalar_58 (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by norm_num

private theorem scalar_error :
    Real.exp ((3/2:ℝ)/Real.log 100000+1/100000) ≤ 57/50 := by
  have small : (3/2:ℝ)/Real.log 100000 + 1/100000 ≤ 131/1000 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3/2)
      (by norm_num : (0:ℝ) < 23/2) log_N
    linarith only [h]
  have exp := Real.exp_bound' (x:=131/1000) (by norm_num) (by norm_num) (n:=8) (by decide)
  apply (Real.exp_le_exp.mpr small).trans
  norm_num [Finset.sum_range_succ, Nat.factorial] at exp ⊢
  linarith only [exp]

private theorem prime_of_mem_primes {n p : ℕ} (h : p ∈ primes n) : p.Prime :=
  (Finset.mem_filter.mp h).2

attribute [local irreducible] LPPPrimeProduct59.primes in
private theorem anchored_large
    (anchor : (fraction (primes 100000))⁻¹ ≤ (103/5:ℝ)) {x : ℕ}
    (big : 100000 ≤ x) : (1/5:ℝ) ≤ (value (primes x))^2 := by
  let P := primes x
  let q := fraction P
  have fraction_primes_pos (n : ℕ) : 0 < fraction (primes n) :=
    fraction_pos (primes n) (fun _ h => prime_of_mem_primes h)
  have qpos : 0 < q := fraction_primes_pos x
  have oldpos := fraction_primes_pos 100000
  have L : 0 < Real.log (100000:ℝ) := by linarith only [log_N]
  have xge : (100000:ℝ) ≤ x := by exact_mod_cast big
  have xp : 0 < (x:ℝ) := by linarith only [xge]
  have lxge : Real.log 100000 ≤ Real.log (x:ℝ) := Real.log_le_log (by norm_num) xge
  have lx : 0 < Real.log (x:ℝ) := L.trans_le lxge
  have h := BitGenusAnalyticAbel.anchored_100000 big
  change Real.log q⁻¹ ≤ Real.log (fraction (primes 100000))⁻¹ +
    (Real.log (Real.log (x:ℝ))-Real.log (Real.log 100000)) +
    (3/2:ℝ)/Real.log 100000 + 1/100000 at h
  have exp' : q⁻¹ ≤ (fraction (primes 100000))⁻¹ *
      (Real.log (x:ℝ)/Real.log 100000) *
      Real.exp ((3/2:ℝ)/Real.log 100000+1/100000) := by
    calc
      q⁻¹ ≤ Real.exp
        ((Real.log (fraction (primes 100000))⁻¹ +
            (Real.log (Real.log (x:ℝ))-Real.log (Real.log 100000))) +
          ((3/2:ℝ)/Real.log 100000+1/100000)) := by
            rw [← Real.exp_log (inv_pos.mpr qpos)]
            exact Real.exp_le_exp.mpr (by linarith only [h])
      _ = _ := by
        rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_log (inv_pos.mpr oldpos),
          Real.exp_log lx, Real.exp_log L]
  have mult := mul_le_mul
    (mul_le_mul_of_nonneg_right anchor (div_nonneg lx.le L.le))
    scalar_error
    (Real.exp_pos ((3/2:ℝ)/Real.log 100000+1/100000)).le
    (mul_nonneg (by norm_num : 0 ≤ (103/5:ℝ)) (div_nonneg lx.le L.le))
  have theta := BitGenusAnalyticTheta.lower x big
  have pos : 0 < (2/5:ℝ)*(x:ℝ) := by linarith only [xge]
  have prodpos : 0 < (primorial P:ℝ) := by
    rw [primorial, Nat.cast_prod]
    exact Finset.prod_pos fun i hi => by
      exact_mod_cast (prime_of_mem_primes hi).pos
  have lowerScale : Real.log ((2/5:ℝ)*(x:ℝ)) ≤ scale P := by
    unfold scale
    exact Real.log_le_log pos (theta.trans (Real.log_le_log prodpos (le_max_left _ _)))
  have theta0 : 0 < Real.log (40000:ℝ) := by linarith only [log_theta_N]
  have ratio : Real.log (x:ℝ)/Real.log 100000 ≤ Real.log ((2/5:ℝ)*(x:ℝ))/Real.log 40000 := by
    apply (div_le_div_iff₀ L theta0).mpr
    have neg : Real.log (2/5:ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have cross := mul_le_mul_of_nonpos_right lxge neg
    rw [show (40000:ℝ) = (2/5:ℝ)*100000 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) xp.ne']
    nlinarith only [cross]
  have cap : (103/5:ℝ) * (57/50) / Real.log 40000 ≤ 223/100 := by
    apply (div_le_iff₀ theta0).mpr
    linarith only [log_theta_N]
  have scpos := scale_pos P
  have estimate : q⁻¹ ≤ (223/100:ℝ)*scale P := by
    calc
      q⁻¹ ≤ (103/5:ℝ)*(Real.log (x:ℝ)/Real.log 100000)*(57/50) := exp'.trans mult
      _ ≤ (103/5:ℝ)*(Real.log ((2/5:ℝ)*(x:ℝ))/Real.log 40000)*(57/50) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (by norm_num)) (by norm_num)
      _ = ((103/5:ℝ)*(57/50)/Real.log 40000)*Real.log ((2/5:ℝ)*(x:ℝ)) := by ring
      _ ≤ ((103/5:ℝ)*(57/50)/Real.log 40000)*scale P :=
        mul_le_mul_of_nonneg_left lowerScale (div_nonneg (by norm_num) theta0.le)
      _ ≤ (223/100:ℝ)*scale P := mul_le_mul_of_nonneg_right cap scpos.le
  have mul := mul_le_mul_of_nonneg_right estimate qpos.le
  rw [inv_mul_cancel₀ qpos.ne'] at mul
  have target : (100/223:ℝ) ≤ value P := by
    change (100/223:ℝ) ≤ scale P * q
    linarith only [mul]
  exact (by norm_num : (1/5:ℝ) ≤ (100/223)^2).trans
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100/223) target 2)

theorem input
    (finite : ∀ x : ℕ, x < 100000 → (1/5:ℝ) ≤ (value (primes x))^2)
    (anchor : (fraction (primes 100000))⁻¹ ≤ (103/5:ℝ)) :
    PrimeProductInput := by
  intro n _
  let P := n.primeFactors
  have lower : (1/5:ℝ) ≤ (value P)^2 := by
    rcases P.eq_empty_or_nonempty with empty | nonempty
    · have small := finite 0 (by decide)
      have eq : primes 0 = P := (by decide : primes 0 = ∅).trans empty.symm
      rwa [eq] at small
    · let x := Nat.nth Nat.Prime (P.card-1)
      have h : (1/5:ℝ) ≤ (value (primes x))^2 := by
        by_cases largeCutoff : 100000 ≤ x
        · exact anchored_large anchor largeCutoff
        · exact finite x (Nat.lt_of_not_ge largeCutoff)
      have nonneg : 0 ≤ value (primes x) :=
        mul_nonneg (scale_pos _).le (fraction_pos _ (fun _ h => (Finset.mem_filter.mp h).2)).le
      exact h.trans (pow_le_pow_left₀ nonneg
        (prefix_min P nonempty (fun _ hp => Nat.prime_of_mem_primeFactors hp)) 2)
  change (1:ℝ)/(5*(scale P)^2) ≤ (fraction P)^2
  have scalePositive := scale_pos P
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 5*(scale P)^2)).mpr
  rw [value,mul_pow] at lower
  have b := mul_le_mul_of_nonneg_left lower (by norm_num : (0:ℝ) ≤ 5)
  ring_nf at b ⊢
  exact b

end BitGenusAnalyticAnchored

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticAnchored.input
