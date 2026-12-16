module

public import DyadicSaddle
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-! Astra 6.2. Quantitative variation of the actual finite Euler-product
saddle. No asymptotic estimate of a derivative is an input. -/
namespace SaddleVariation
open Finset Real DyadicSaddle
open scoped BigOperators Classical

theorem derivative (y : ℕ) {β : ℝ} (bp : 0<β) :
    HasDerivAt (pressure y) (-curvature y β) β := by
  unfold pressure curvature
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro p hp
  have pp := Nat.prime_of_mem_primesBelow hp
  let l := Real.log p
  have lp : 0<l := Real.log_pos (show 1<(p:ℝ) by exact_mod_cast pp.one_lt)
  have dp : Real.exp (β*l)-1≠0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos bp lp)).ne'
  have d := (hasDerivAt_const β l).div ((((hasDerivAt_id β).mul_const l).exp).sub_const 1) dp
  apply d.congr_deriv
  change (0*(Real.exp (β*l)-1)-l*(Real.exp (β*l)*(1*l)))/(Real.exp (β*l)-1)^2 =
    -(l^2*Real.exp (β*l)/(Real.exp (β*l)-1)^2)
  ring

theorem positiveBend (y : ℕ) (two : 2≤y) {β : ℝ} (bp : 0<β) : 0<curvature y β := by
  have member : 2∈(y+1).primesBelow := Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩
  have den : Real.exp (β*Real.log 2)-1≠0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos bp (Real.log_pos (by norm_num)))).ne'
  apply sum_pos' (fun p _ => div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (sq_nonneg _))
  exact ⟨2,member,div_pos (mul_pos (sq_pos_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))) (Real.exp_pos _)) (sq_pos_of_ne_zero den)⟩

theorem anti (y : ℕ) (two : 2≤y) {a b : ℝ} (ap : 0<a) (ab : a<b) :
    pressure y b<pressure y a := by
  obtain ⟨t,ht,h⟩ := exists_hasDerivAt_eq_slope (pressure y) (fun t => -curvature y t) ab
    (fun t ht => (derivative y (ap.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => derivative y (ap.trans ht.1))
  have neg : (pressure y b-pressure y a)/(b-a)<0 := h ▸ neg_neg_of_pos (positiveBend y two (ap.trans ht.1))
  have below := (div_lt_iff₀ (sub_pos.mpr ab)).mp neg
  linarith

theorem unique (e : ℕ) (wide : 64≤e) (u : ℝ) (large : 2048≤u)
    (range : 8*u≤tilt (band e) (3/4)) :
    let y : ℕ := 2^e
    ∃!β, β∈Set.Icc (3/4:ℝ) 1 ∧ pressure y β=u*Real.log y := by
  intro y
  obtain ⟨β,beta,val⟩ := existsSaddle e wide u large range
  refine ⟨β,⟨beta,val⟩,?_⟩
  intro γ hy
  have bp : 0<β := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) beta.1
  have gp : 0<γ := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4) hy.1.1
  have tw : 2≤y := Nat.succ_le_of_lt (one_lt_pow₀ (by decide : 1<2) (by omega : e≠0))
  rcases lt_trichotomy γ β with h|h|h
  · exact ((anti y tw gp h).ne (val.trans hy.2.symm)).elim
  · exact h
  · exact ((anti y tw bp h).ne (hy.2.trans val.symm)).elim

theorem ordered (e : ℕ) (wide : 64≤e) {a b : ℝ} (ap : 1/2≤a) (ab : a≤b) (bo : b≤1)
    (large : 2048*Real.log ((2^e:ℕ):ℝ)≤pressure (2^e) b) :
    let y : ℕ := 2^e
    (b-a)*pressure y b*Real.log y≤128*(pressure y a-pressure y b) := by
  intro y
  rcases eq_or_lt_of_le ab with rfl|lt
  · simp
  have a0 : 0<a := by linarith
  have tw : 2≤y := Nat.succ_le_of_lt (one_lt_pow₀ (by decide : 1<2) (by omega : e≠0))
  have ly := Real.log_pos (show 1<(y:ℝ) by exact_mod_cast tw)
  obtain ⟨t,ht,der⟩ := exists_hasDerivAt_eq_slope (pressure y) (fun t => -curvature y t) lt
    (fun v hv => (derivative y (a0.trans_le hv.1)).continuousAt.continuousWithinAt)
    (fun v hv => derivative y (a0.trans hv.1))
  let u := pressure y t/Real.log y
  have eq : pressure y t=u*Real.log y := (div_mul_cancel₀ _ ly.ne').symm
  have le := (anti y tw (a0.trans ht.1) ht.2).le
  have hu : 2048≤u := (le_div_iff₀ ly).mpr (large.trans le)
  have steep := (DyadicSaddle.steep e wide u t hu (ap.trans ht.1.le) (ht.2.le.trans bo) eq).2
  change u*(Real.log y)^2/128≤curvature y t at steep
  have base : pressure y b*Real.log y ≤ 128*curvature y t := by
    rw [eq] at le
    nlinarith only [steep,mul_le_mul_of_nonneg_right le ly.le]
  have diff := (eq_div_iff (sub_pos.mpr lt).ne').mp der
  nlinarith only [diff,mul_le_mul_of_nonneg_left base (sub_nonneg.mpr ab)]

theorem lipschitz (e : ℕ) (wide : 64≤e) {a b : ℝ} (ha : a∈Set.Icc (1/2:ℝ) 1)
    (hb : b∈Set.Icc (1/2:ℝ) 1) (X Y : ℝ) (sa : pressure (2^e) a=X) (sb : pressure (2^e) b=Y)
    (large : 2048*Real.log ((2^e:ℕ):ℝ)≤min X Y) :
    |a-b| * (min X Y)*Real.log ((2^e:ℕ):ℝ)≤128 * |X-Y| := by
  have two : 2≤2^e := Nat.succ_le_of_lt (one_lt_pow₀ (by decide : 1<2) (by omega : e≠0))
  rcases lt_trichotomy a b with lt|rfl|gt
  · have byx := (anti _ two (lt_of_lt_of_le (by norm_num) ha.1) lt).le
    rw [sa,sb] at byx
    rw [min_eq_right byx] at large ⊢
    have lower := ordered e wide ha.1 lt.le hb.2 (sb ▸ large)
    simpa only [sa,sb,abs_of_nonpos (sub_nonpos.mpr lt.le),neg_sub,abs_of_nonneg (sub_nonneg.mpr byx)] using lower
  · rw [sub_self,abs_zero,zero_mul,zero_mul]
    positivity
  · have byx := (anti _ two (lt_of_lt_of_le (by norm_num) hb.1) gt).le
    rw [sa,sb] at byx
    rw [min_eq_left byx] at large ⊢
    have lower := ordered e wide hb.1 gt.le ha.2 (sa ▸ large)
    simpa only [sa,sb,abs_of_nonneg (sub_nonneg.mpr gt.le),abs_of_nonpos (sub_nonpos.mpr byx),neg_sub] using lower

end SaddleVariation
#print axioms SaddleVariation.derivative
#print axioms SaddleVariation.unique
#print axioms SaddleVariation.lipschitz
