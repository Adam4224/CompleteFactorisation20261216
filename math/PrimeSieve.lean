module

public import AdditiveSieve
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The additive inequality at the actual rational frequencies
k/Q used by the sampling-prime average. -/
open Finset
open scoped BigOperators
namespace PrimeSieve

theorem unequalCross {q r k l : ℕ} (hq : q.Prime) (hr : r.Prime)
    (k0 : 0<k) (kq : k<q) (diff : q≠r ∨ k≠l) : k*r≠l*q := by
  intro e
  have dvd : q ∣ k*r := e ▸ dvd_mul_left q l
  have qr := (hq.dvd_mul.mp dvd).resolve_left (Nat.not_dvd_of_pos_of_lt k0 kq)
  have eq := (Nat.prime_dvd_prime_iff_eq hq hr).mp qr
  subst r
  exact diff.elim (fun n => n rfl) (fun n => n (Nat.eq_of_mul_eq_mul_right hq.pos e))

theorem fractionSeparation {M q r k l : ℕ} (hq : q.Prime) (hr : r.Prime)
    (qM : q≤M) (rM : r≤M) (k0 : 0<k) (kq : k<q) (diff : q≠r ∨ k≠l) :
    (1:ℝ)/(M:ℝ)^2 ≤ |(k:ℝ)/q - (l:ℝ)/r| := by
  have ineq := unequalCross hq hr k0 kq diff
  have gap : (1:ℝ) ≤ |(k:ℝ)*r - (l:ℝ)*q| := by
    rcases lt_or_gt_of_ne ineq with lt | gt
    · have b : (k:ℝ)*r+1 ≤ (l:ℝ)*q := by exact_mod_cast Nat.succ_le_of_lt lt
      rw [abs_of_nonpos (by linarith : (k:ℝ)*r - (l:ℝ)*q≤0)]; linarith
    · have b : (l:ℝ)*q+1 ≤ (k:ℝ)*r := by exact_mod_cast Nat.succ_le_of_lt gt
      rw [abs_of_nonneg (by linarith : 0≤(k:ℝ)*r - (l:ℝ)*q)]; linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have rp : 0 < (r:ℝ) := by exact_mod_cast hr.pos
  have den : (q:ℝ)*r ≤ (M:ℝ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul qM rM
  have identity : (k:ℝ)/q - (l:ℝ)/r = ((k:ℝ)*r-(l:ℝ)*q)/((q:ℝ)*r) := by field_simp <;> ring
  rw [identity,abs_div,abs_of_pos (mul_pos qp rp)]
  exact (one_div_le_one_div_of_le (mul_pos qp rp) den).trans (div_le_div_of_nonneg_right gap (mul_pos qp rp).le)

theorem primeLargeSieve (M : ℕ) (pos : 0<M) (moduli : Finset ℕ)
    (primes : ∀ q ∈ moduli, q.Prime) (limit : ∀ q ∈ moduli, q≤M)
    (s : Finset ℕ) (a : ℕ → ℂ) (T : ℕ) (bound : ∀ n ∈ s, n≤T) :
    (∑ q ∈ moduli, ∑ k ∈ Ico 1 q, ‖AdditiveSieve.poly s a ((k:ℝ)/q)‖^2) ≤
      ((M:ℝ)^2 + 4*Real.pi*(T+1)) * ∑ n ∈ s, ‖a n‖^2 := by
  let pts := moduli.sigma (fun q => Ico 1 q)
  let z : (Σ _q : ℕ, ℕ) → ℝ := fun i => (i.2:ℝ)/i.1
  let δ : ℝ := 1/(M:ℝ)^2
  have mR : 0<(M:ℝ) := by exact_mod_cast pos
  have hd : 0<δ := by dsimp only [δ]; positivity
  have upper : ∀ i ∈ pts, z i+δ≤1 := by
    rintro ⟨q,k⟩ hi
    obtain ⟨qm,ki⟩ := mem_sigma.mp hi
    obtain ⟨_,kq⟩ := mem_Ico.mp ki
    have qp : 0<(q:ℝ) := by exact_mod_cast (primes q qm).pos
    have qM : (q:ℝ)≤M := by exact_mod_cast limit q qm
    have m1 : (1:ℝ)≤M := by exact_mod_cast pos
    have dd : δ ≤ 1/q := one_div_le_one_div_of_le qp (by nlinarith [mul_nonneg mR.le (sub_nonneg.mpr m1)])
    have kk : (k:ℝ)+1≤q := by exact_mod_cast Nat.succ_le_of_lt kq
    change (k:ℝ)/q+δ≤1
    apply (add_le_add_right dd _).trans
    rw [← add_div,div_le_iff₀ qp,one_mul]; exact kk
  have sep : ∀ i ∈ pts, ∀ j ∈ pts, i ≠ j → δ ≤ |z i-z j| := by
    rintro ⟨q,k⟩ hi ⟨r,l⟩ hj hn
    obtain ⟨qm,ki⟩ := mem_sigma.mp hi
    obtain ⟨rm,_⟩ := mem_sigma.mp hj
    obtain ⟨k0,kq⟩ := mem_Ico.mp ki
    exact fractionSeparation (primes q qm) (primes r rm) (limit q qm) (limit r rm) k0 kq
      (by by_contra! h; exact hn (Sigma.ext h.1 (heq_of_eq h.2)))
  have H := AdditiveSieve.largeSieve pts z hd (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    upper sep s a T bound
  simp only [pts,sum_sigma,z] at H
  change (1/(M:ℝ)^2)*_ ≤ (1+(1/(M:ℝ)^2)*_)*_ at H
  have hh := mul_le_mul_of_nonneg_left H (sq_nonneg (M:ℝ))
  field_simp [mR.ne'] at hh
  exact hh

end PrimeSieve
#print axioms PrimeSieve.primeLargeSieve
