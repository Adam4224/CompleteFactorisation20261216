module

public import BitGenusAnalyticPsi
public import LPPPrimeProduct59

@[expose] public section

/-! Astra 6.2. Discrete Abel summation bounds the growing prime
product from a single finite anchor and elementary Mangoldt bounds. -/

noncomputable section
namespace BitGenusAnalyticAbel

open Finset BitGenusAnalyticFractional LPPPrimeProduct59
open scoped BigOperators ArithmeticFunction Classical

private def rem (n : ℕ) : ℝ := fractional n - Real.log n
private def w (n : ℕ) : ℝ := 1/Real.log n
def loglog (n : ℕ) : ℝ := Real.log (Real.log n)

private theorem log_pos_nat {n : ℕ} (h : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

private theorem main_step {n : ℕ} (hn : 2 ≤ n) :
    (Real.log (n+1:ℕ)-Real.log n)*w (n+1) ≤ loglog (n+1)-loglog n := by
  have low := log_pos_nat hn
  have high := log_pos_nat (show 2 ≤ n+1 by omega)
  have h := Real.log_le_sub_one_of_pos (div_pos low high)
  rw [Real.log_div low.ne' high.ne'] at h
  unfold w loglog
  have eq : (Real.log (n+1:ℕ)-Real.log n) * (1/Real.log (n+1:ℕ)) =
      1 - Real.log n / Real.log (n+1:ℕ) := by
    rw [mul_one_div, sub_div, div_self high.ne']
  rw [eq]
  linarith only [h]

private theorem fractional_step (n : ℕ) :
    fractional (n+1)-fractional n = Λ (n+1)/((n+1:ℕ):ℝ) := by
  unfold fractional
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le n), add_sub_cancel_left]

theorem weighted_tail {a b : ℕ} (ab : a ≤ b) (a2 : 2 ≤ a)
    (range : ∀ x ≥ a, Real.log x-1 ≤ fractional x ∧ fractional x ≤ Real.log x+1/2) :
    (∑ d ∈ Ioc a b, Λ d / ((d:ℝ)*Real.log d)) ≤
      loglog b - loglog a + (3/2:ℝ)/Real.log a := by
  have bounds (x : ℕ) (hx : a ≤ x) : -1 ≤ rem x ∧ rem x ≤ 1/2 := by
    have r := range x hx
    exact ⟨by unfold rem; linarith only [r.1], by unfold rem; linarith only [r.2]⟩
  have mono (n : ℕ) (hn : a ≤ n) : w (n+1) ≤ w n := by
    apply one_div_le_one_div_of_le (log_pos_nat (a2.trans hn))
    apply Real.log_le_log (by exact_mod_cast (show 0 < n by omega))
    exact_mod_cast Nat.le_succ n
  have strong :
      (∑ d ∈ Ioc a b, Λ d / ((d:ℝ)*Real.log d)) ≤
        loglog b - loglog a + (rem b-1/2)*w b + (3/2:ℝ)*w a := by
    induction b,ab using Nat.le_induction with
    | base =>
      have nn : 0 ≤ w a := by unfold w; exact one_div_nonneg.mpr (log_pos_nat a2).le
      have l := mul_le_mul_of_nonneg_right (bounds a le_rfl).1 nn
      simp only [Ioc_self, sum_empty, sub_self, zero_add]
      linarith only [l]
    | succ n hn ih =>
      have shift := mul_le_mul_of_nonpos_left (mono n hn) (sub_nonpos.mpr (bounds n hn).2)
      have main := main_step (a2.trans hn)
      have eq : Λ (n+1) / (((n+1:ℕ):ℝ)*Real.log (n+1:ℕ)) =
          (rem (n+1)-rem n)*w (n+1) + (Real.log (n+1:ℕ)-Real.log n)*w (n+1) := by
        unfold w rem
        rw [show fractional (n+1)-Real.log (n+1:ℕ)-(fractional n-Real.log n) =
          (fractional (n+1)-fractional n)-(Real.log (n+1:ℕ)-Real.log n) by ring, fractional_step, div_mul_eq_div_div]
        ring
      rw [Finset.sum_Ioc_succ_top hn, eq]
      linarith only [ih,shift,main]
  have tail := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bounds b ab).2)
    (one_div_nonneg.mpr (log_pos_nat (a2.trans ab)).le)
  unfold w at strong
  change (rem b-1/2)*(1/Real.log b) ≤ 0 at tail
  rw [mul_one_div (3/2:ℝ) (Real.log a)] at strong
  linarith only [strong,tail]

private theorem logarithm_term {p : ℕ} (hp : 2 ≤ p) :
    -Real.log (1-1/(p:ℝ)) ≤ 1/(p:ℝ)+1/((p:ℝ)*((p:ℝ)-1)) := by
  have r : (2:ℝ) ≤ p := by exact_mod_cast hp
  have pos : (0:ℝ) < p := by linarith only [r]
  have sub : 0 < (p:ℝ)-1 := by linarith only [r]
  have f : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one pos).mpr (by linarith only [r]))
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr f)
  rw [Real.log_inv] at h
  have eq : (1-1/(p:ℝ))⁻¹-1 = 1/(p:ℝ)+1/((p:ℝ)*((p:ℝ)-1)) := by
    have shape : (1-1/(p:ℝ)) = ((p:ℝ)-1)/(p:ℝ) := by field_simp
    rw [shape, inv_div]
    field_simp [pos.ne',sub.ne'] <;> ring
  exact h.trans_eq eq

private theorem telescope {a b : ℕ} (ab : a ≤ b) (a0 : 0 < a) :
    (∑ d ∈ Ioc a b, 1/((d:ℝ)*((d:ℝ)-1))) = 1/(a:ℝ)-1/(b:ℝ) := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top hn, ih, Nat.cast_succ]
    have n0 : (n:ℝ) ≠ 0 := by exact_mod_cast (a0.trans_le hn).ne'
    have ns : (n:ℝ)+1 ≠ 0 := by positivity
    rw [add_sub_cancel_right]
    field_simp [n0,ns]
    ring

private theorem log_product (x : ℕ) :
    Real.log (fraction (primes x))⁻¹ = ∑ p ∈ primes x, -Real.log (1-1/(p:ℝ)) := by
  unfold fraction
  rw [Real.log_inv, Real.log_prod, Finset.sum_neg_distrib]
  intro p hp
  have pp := (Finset.mem_filter.mp hp).2
  have pos : (0:ℝ) < p := by exact_mod_cast pp.pos
  have gt : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  exact (sub_pos.mpr ((div_lt_one pos).mpr gt)).ne'

theorem anchored_log {a b : ℕ} (ab : a ≤ b) (a2 : 2 ≤ a)
    (range : ∀ x ≥ a, Real.log x-1 ≤ fractional x ∧ fractional x ≤ Real.log x+1/2) :
    Real.log (fraction (primes b))⁻¹ ≤ Real.log (fraction (primes a))⁻¹ +
      (loglog b - loglog a) + (3/2:ℝ)/Real.log a + 1/(a:ℝ) := by
  rw [log_product, log_product]
  have old : (primes b).filter (fun p => p ≤ a) = primes a := by
    ext p
    simp only [primes, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨⟨_,hp⟩,_ha⟩ => ⟨by omega,hp⟩,
      fun ⟨_ha,hp⟩ => ⟨⟨by omega,hp⟩,by omega⟩⟩
  have band : (primes b).filter (fun p => ¬ p ≤ a) = (Ioc a b).filter Nat.Prime := by
    ext p
    simp only [primes, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨fun ⟨⟨_hb,hp⟩,_ha⟩ => ⟨⟨by omega,by omega⟩,hp⟩,
      fun ⟨⟨_ha,_hb⟩,hp⟩ => ⟨⟨by omega,hp⟩,by omega⟩⟩
  have cut := Finset.sum_filter_add_sum_filter_not (primes b) (fun p => p ≤ a)
    (fun p => -Real.log (1-1/(p:ℝ)))
  rw [old, band] at cut
  have term : (∑ p ∈ (Ioc a b).filter Nat.Prime, -Real.log (1-1/(p:ℝ))) ≤
      ∑ d ∈ Ioc a b, (Λ d / ((d:ℝ)*Real.log d) + 1/((d:ℝ)*((d:ℝ)-1))) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro d hd
    have two : 2 ≤ d := a2.trans (Finset.mem_Ioc.mp hd).1.le
    have dp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have d1 : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
    have ld := log_pos_nat two
    by_cases prime : d.Prime
    · rw [if_pos prime, ArithmeticFunction.vonMangoldt_apply_prime prime]
      have eq : Real.log d / ((d:ℝ)*Real.log d) = 1/(d:ℝ) := by
        field_simp [ld.ne']
      rw [eq]
      exact logarithm_term two
    · rw [if_neg prime]
      exact add_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg dp.le ld.le))
        (div_nonneg zero_le_one (mul_nonneg dp.le (sub_nonneg.mpr d1.le)))
  rw [Finset.sum_add_distrib, telescope ab (by omega)] at term
  have h := weighted_tail ab a2 range
  have nonneg : 0 ≤ (1:ℝ)/(b:ℝ) := by positivity
  linarith only [cut,term,h,nonneg]

theorem anchored_100000 {x : ℕ} (hx : 100000 ≤ x) :
    Real.log (fraction (primes x))⁻¹ ≤ Real.log (fraction (primes 100000))⁻¹ +
      (loglog x-loglog 100000) + (3/2:ℝ)/Real.log 100000 + 1/100000 :=
  anchored_log hx (by decide) BitGenusAnalyticPsi.fractional_large

end BitGenusAnalyticAbel

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticAbel.anchored_100000
