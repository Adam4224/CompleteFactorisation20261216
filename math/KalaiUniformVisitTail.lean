module

public import FiniteKalaiDistortion

@[expose] public section

/-! Astra 6.2. Exponential tails in blocks of the logarithmic expected
visit count, uniformly over all continuation states of one factor draw. -/
noncomputable section
namespace KalaiUniformVisitTail
open Finset KalaiVisitMean KalaiWork
open scoped BigOperators

theorem decreasing (m : ℕ) (mp : 0<m) : Antitone (fun t=>survival t m) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing m with
  | zero =>
    have h:=survival_geometric m 1 m mp le_rfl
    rw [pow_one] at h
    exact h.trans (sub_le_self _ (one_div_nonneg.mpr (Nat.cast_nonneg m)))
  | succ t ih =>
    change (∑j∈Icc 2 m,survival (t+1) j)/(m:ℝ)≤(∑j∈Icc 2 m,survival t j)/(m:ℝ)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    apply sum_le_sum
    intro j hj
    exact ih j ((by decide : 0<2).trans_le (mem_Icc.mp hj).1)

theorem markov (m t : ℕ) (mp : 0<m) :
    (t:ℝ)*survival t m≤mean m := by
  have sum:=sum_le_sum (s:=range t) (f:=fun _=>survival t m) (g:=fun j=>survival j m)
    (fun j hj=>(decreasing m mp) (mem_range.mp hj).le)
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  rw [←steps_eq_sum] at sum
  exact sum.trans (truncated t m mp)

theorem block (M t s : ℕ) {q : ℝ} (tail : ∀m,0<m → m≤M → survival s m≤q)
    (m : ℕ) (mp : 0<m) (fit : m≤M) :
    survival (t+s) m≤q*survival t m := by
  induction t generalizing m with
  | zero => simpa only [zero_add,survival,mul_one] using tail m mp fit
  | succ t ih =>
    rw [Nat.succ_add]
    change (∑j∈Icc 2 m,survival (t+s) j)/(m:ℝ)≤q*((∑j∈Icc 2 m,survival t j)/(m:ℝ))
    rw [←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
    exact sum_le_sum (fun j hj=>ih j ((by decide : 0<2).trans_le (mem_Icc.mp hj).1) ((mem_Icc.mp hj).2.trans fit))

theorem geometric (M s v m : ℕ) (mp : 0<m) (fit : m≤M)
    (length : 2*mean M≤(s:ℝ)) :
    survival (v*s) m≤(1/2:ℝ)^v := by
  have meanpos : 1≤mean M := by
    unfold mean
    have h : (0:ℝ)≤(_root_.harmonic (M-1):ℝ) := by unfold harmonic;positivity
    linarith only [h]
  have sp : (0:ℝ)<s := by linarith only [length,meanpos]
  have half (j : ℕ) (jp : 0<j) (le : j≤M) : survival s j≤1/2 := by
    have v:=(markov j s jp).trans (mean_monotone le)
    apply (mul_le_mul_iff_right₀ sp).mp
    linarith only [v,length]
  induction v with
  | zero => simp [survival]
  | succ v ih =>
    rw [Nat.succ_mul,pow_succ']
    exact (block M (v*s) s half m mp fit).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

end KalaiUniformVisitTail
set_option linter.hashCommand false in
#print axioms KalaiUniformVisitTail.geometric
