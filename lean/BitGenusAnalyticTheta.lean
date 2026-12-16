module

public import BitGenusAnalyticPsi
public import ProbePrimePowerTrimming
public import LPPPrimeProduct59
public import Batteries.Tactic.OpenPrivate
import all ProbePrimePowerTrimming

@[expose] public section

/-! Astra 6.2. The elementary lower bound for theta on the large
conductor-prime range follows from the central binomial coefficient
and the already checked prime-power trimming argument. -/

noncomputable section
namespace BitGenusAnalyticTheta

open Finset BitGenusAnalyticChebyshev LPPPrimeProduct59
open scoped BigOperators ArithmeticFunction Classical
open private trimming from ProbePrimePowerTrimming

set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

private theorem prime_log (x : ℕ) :
    Real.log (primorial (primes x):ℝ) = ∑ p ∈ primes x, Real.log (p:ℝ) := by
  rw [primorial, Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

private theorem remainder_bound {x : ℕ} (xp : 0 < x) :
    psi x - Real.log (primorial (primes x):ℝ) ≤ Real.sqrt x * Real.log x := by
  let U := (Ioc 0 x).filter (fun d => ¬ d.Prime)
  let P := U.filter IsPrimePow
  have rep (d : P) : ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p^k=d.val := by
    have hm := Finset.mem_filter.mp d.property
    obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff _).mp hm.2
    have k2 : 2 ≤ k := by
      by_contra! low
      have one : k=1 := by omega
      rw [one,pow_one] at eq
      exact (Finset.mem_filter.mp hm.1).2 (eq ▸ hp)
    exact ⟨p,k,hp,k2,eq⟩
  choose p k prime expn repr using rep
  let f : P → ℕ × ℕ := fun d => (p d,k d)
  let pairs := (Finset.univ : Finset P).image f
  have inject : Function.Injective f := by
    intro a b eq
    apply Subtype.ext
    exact (repr a).symm.trans ((congrArg (fun q : ℕ × ℕ => q.1^q.2) eq).trans (repr b))
  have trim := trimming pairs id (fun _ => 1) (fun _ => (0 : Fin 1))
    (fun a b e _ => show a=b from e) xp (by
      intro q hq
      obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hq
      refine ⟨(prime d).two_le, by have := expn d; dsimp [f]; omega, ?_, ?_⟩
      · simpa only [one_mul,f] using expn d
      · change p d ^ (1 * k d) ≤ x
        rw [one_mul, repr d]
        exact (Finset.mem_Ioc.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp d.property).1).1).2)
  change (∑ q ∈ pairs, Real.log ((q.1:ℝ)^1)) ≤ _ at trim
  rw [Finset.sum_image (fun _ _ _ _ eq=>inject eq)] at trim
  simp only [f, pow_one, Nat.cast_one, one_mul] at trim
  have val (d : P) : Real.log (p d:ℝ) = Λ d.val := by
    rw [← repr d, ArithmeticFunction.vonMangoldt_apply_pow (by have := expn d; omega),
      ArithmeticFunction.vonMangoldt_apply_prime (prime d)]
  simp_rw [val] at trim
  rw [Finset.sum_coe_sort P] at trim
  have prime_cut : (Ioc 0 x).filter Nat.Prime = primes x := by
    ext d
    simp only [primes, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_,hd⟩,hdp⟩
      exact ⟨by omega, hdp⟩
    · rintro ⟨hd,hdp⟩
      exact ⟨⟨hdp.pos,by omega⟩,hdp⟩
  have split := Finset.sum_filter_add_sum_filter_not (Ioc 0 x) Nat.Prime (fun d=>Λ d)
  rw [prime_cut] at split
  change (∑ d ∈ primes x, Λ d) + ∑ d ∈ U, Λ d = psi x at split
  have first : (∑ d ∈ primes x, Λ d) = Real.log (primorial (primes x):ℝ) := by
    rw [prime_log]
    exact Finset.sum_congr rfl fun d hd =>
      ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hd).2
  have tail : (∑ d ∈ P, Λ d) = ∑ d ∈ U, Λ d := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd outside
    apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
    exact fun h => outside (Finset.mem_filter.mpr ⟨hd,h⟩)
  rw [first, ← tail] at split
  linarith only [split,trim]

private theorem log_bound {x : ℕ} (xp : 0 < x) :
    Real.log (x:ℝ) ≤ 2*Real.sqrt (x:ℝ) := by
  have x0 : 0 < (x:ℝ) := by exact_mod_cast xp
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr x0)
  rw [Real.log_sqrt x0.le] at h
  linarith only [h]

theorem lower (x : ℕ) (big : 100000 ≤ x) :
    (2/5:ℝ)*(x:ℝ) ≤ Real.log (primorial (primes x):ℝ) := by
  let n := x/2
  have n4 : 4 ≤ n := by dsimp [n]; omega
  have np : 0 < n := by omega
  have xp : 0 < x := by omega
  have x0 : 0 < (x:ℝ) := by exact_mod_cast xp
  have huge : (100000:ℝ) ≤ x := by exact_mod_cast big
  have bin := Nat.four_pow_lt_mul_centralBinom n n4
  have lg := Real.log_lt_log (by positivity : 0 < (4:ℝ)^n)
    (by exact_mod_cast bin : (4:ℝ)^n < (n:ℝ)*(n.centralBinom:ℝ))
  have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast np.ne'
  have c0 : (n.centralBinom:ℝ) ≠ 0 := by exact_mod_cast n.centralBinom_ne_zero
  rw [Real.log_mul n0 c0, Real.log_pow, show (4:ℝ)=2^2 by norm_num, Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have hψ := (binomial_bounds n).2.trans (BitGenusAnalyticPsi.psi_mono (by dsimp [n]; omega : 2*n ≤ x))
  have nlog : Real.log (n:ℝ) ≤ Real.log (x:ℝ) :=
    Real.log_le_log (by exact_mod_cast np : 0 < (n:ℝ))
      (by exact_mod_cast (show n ≤ x by dsimp [n]; omega))
  have hlog := nlog.trans (log_bound xp)
  have lo2 : (69/100:ℝ) ≤ Real.log 2 :=
    (by norm_num : (69/100:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have realn : (x:ℝ)-1 ≤ 2*(n:ℝ) := by
    have z : x ≤ 2*n+1 := by dsimp [n]; omega
    have r : (x:ℝ) ≤ 2*(n:ℝ)+1 := by exact_mod_cast z
    linarith only [r]
  have main := mul_le_mul_of_nonneg_right realn (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have lowerMain := mul_le_mul_of_nonneg_right lo2 (show 0 ≤ (x:ℝ)-1 by linarith only [huge])
  let s := Real.sqrt (Real.sqrt (x:ℝ))
  have s2 : s^2=Real.sqrt (x:ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have s16 : (16:ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    linarith only [huge]
  have rootSq := Real.sq_sqrt x0.le
  have s4 : s^4 = (x:ℝ) := by
    rw [show s^4 = (s^2)^2 by ring, s2, rootSq]
  have log4 : Real.log (x:ℝ) = 4*Real.log s := by rw [←s4, Real.log_pow]; norm_num
  have logS := Real.log_le_sub_one_of_pos (show 0 < s by linarith only [s16])
  have trim := remainder_bound xp
  have rootB := mul_le_mul_of_nonneg_right (show (256:ℝ) ≤ Real.sqrt (x:ℝ) by
    apply Real.le_sqrt_of_sq_le
    linarith only [huge]) (Real.sqrt_nonneg (x:ℝ))
  have cost : Real.sqrt (x:ℝ)*Real.log x ≤ (x:ℝ)/4 := by
    rw [log4, ←s2, ←s4]
    have mul := mul_le_mul_of_nonneg_right (show 4*Real.log s ≤ 4*s by linarith only [logS]) (sq_nonneg s)
    have cap := mul_le_mul_of_nonneg_right s16 (show 0 ≤ s^3 by positivity)
    nlinarith only [mul,cap]
  have psiLo : (69/100:ℝ)*((x:ℝ)-1) ≤ Real.log (n:ℝ)+psi x := by
    nlinarith only [main, lowerMain, hψ, lg]
  have logSmall : Real.log (n:ℝ) ≤ (x:ℝ)/128 := by
    nlinarith only [hlog, rootB, rootSq]
  linarith only [psiLo, logSmall, trim, cost, huge]

end BitGenusAnalyticTheta

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticTheta.lower
