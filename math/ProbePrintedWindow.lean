module

public import ProbeEffectiveWindow
public import ProbeClassAllowance

@[expose] public section

/-! Astra 6.2. The printed integer precision and the two endpoint
errors in the unconditional effective prime-ideal estimate. -/

noncomputable section
namespace ProbePrintedWindow
open Real

def precision (nb d H Delta D G V : ℕ) : ℕ :=
  let bits := ProbeClassAllowance.bits
  10+nb+d+bits (2*H)+bits (2*Delta)+bits (2*D)+bits (2*G)+bits (2*V)+bits (2*(nb+1))

def xNat (T : ℕ) : ℕ := 2^(T^8)

theorem cast_xNat (T : ℕ) : (xNat T : ℝ) = ProbeEffectiveWindow.window T := by
  simp [xNat, ProbeEffectiveWindow.window]

theorem precision_ge (nb d H Delta D G V : ℕ) :
    let T := precision nb d H Delta D G V
    10 ≤ T ∧ nb ≤ T ∧ d ≤ T ∧ ProbeClassAllowance.bits (2*H) ≤ T ∧
      ProbeClassAllowance.bits (2*Delta) ≤ T ∧ ProbeClassAllowance.bits (2*D) ≤ T ∧
      ProbeClassAllowance.bits (2*G) ≤ T ∧ ProbeClassAllowance.bits (2*V) ≤ T := by
  dsimp only [precision]
  omega

theorem two_dvd_xNat {T : ℕ} (hT : 10 ≤ T) : 2 ∣ xNat T := by
  have hne : T^8 ≠ 0 := pow_ne_zero _ (by omega)
  exact dvd_pow_self _ hne

theorem cast_half_xNat {T : ℕ} (hT : 10 ≤ T) :
    ((xNat T/2 : ℕ) : ℝ) = ProbeEffectiveWindow.window T / 2 := by
  have h := Nat.mul_div_cancel' (two_dvd_xNat hT)
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [← cast_xNat]
  exact_mod_cast (mul_comm _ _).trans h

private theorem exponent_lower {T : ℕ} (hT : 10 ≤ T) : T ≤ T^8 - 1 := by
  have t : 1 ≤ T := by omega
  have hp : T^2 ≤ T^8 := Nat.pow_le_pow_right t (by decide)
  have sq : T+1 ≤ T^2 := by nlinarith
  omega

theorem smaller_than_window {T N : ℕ} (hT : 10 ≤ T) (hn : ProbeClassAllowance.bits (2*N) ≤ T) :
    N < xNat T/2 := by
  rw [xNat, show T^8 = (T^8-1)+1 by have h := exponent_lower hT; omega, pow_succ]
  rw [Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*N)
  have h' : N < 2^(ProbeClassAllowance.bits (2*N)) := by
    change N < 2^(Nat.log 2 (2*N)+1)
    exact Nat.lt_of_le_of_lt (by omega) h
  exact h'.trans_le (Nat.pow_le_pow_right (by decide) (hn.trans (exponent_lower hT)))

theorem termlog_below_threshold {T N : ℕ} (hn : 0 < N) (bits : ProbeClassAllowance.bits (2*N) ≤ T) :
    log (N : ℝ) < T := by
  have hp := ProbeClassAllowance.log_lt_bits (2*N) (by omega)
  have order : log (N : ℝ) ≤ log (↑(2*N) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast (show N ≤ 2*N by omega))
  exact order.trans_lt (hp.trans_le (by exact_mod_cast bits))

theorem endpoint_cutoff {T n disc Delta : ℕ} (hT : 10 ≤ T) (degree : n ≤ 2*T)
    (discpos : 0 < disc) (dsc : disc ≤ Delta) (bits : ProbeClassAllowance.bits (2*Delta) ≤ T) :
    4 * (n : ℝ) * log (disc : ℝ)^2 ≤ log (ProbeEffectiveWindow.window T / 2) := by
  have order := Real.log_le_log (by exact_mod_cast discpos : (0 : ℝ) < disc)
    (by exact_mod_cast dsc : (disc : ℝ) ≤ Delta)
  exact ProbeEffectiveWindow.lo_threshold T n hT degree (Real.log_natCast_nonneg _)
    (order.trans (termlog_below_threshold (discpos.trans_le dsc) bits).le)

def error (c : ℝ) (d T : ℕ) : ℝ :=
  let x := ProbeEffectiveWindow.window T
  let s := log (x/2)
  2*x*(exp (-c*sqrt (s/(2*(d : ℝ)))) + (d : ℝ)*log x*exp (-log x/2))

theorem margin {c : ℝ} {d T : ℕ} (hc : 0 < c) (wide : ProbeEffectiveWindow.threshold c 2 ≤ T)
    (hd : 0 < d) (dT : d ≤ T) : error c d T ≤ ProbeEffectiveWindow.window T / (64 * (d.factorial : ℝ)) := by
  have h := ProbeEffectiveWindow.error_below_margin hc (show (0 : ℝ) ≤ 2 by norm_num) wide hd dT
  have hx := ProbeEffectiveWindow.window_pos T
  have scale := mul_le_mul_of_nonneg_left h hx.le
  apply (le_div_iff₀ (by positivity : 0 < 64 * (d.factorial : ℝ))).mpr
  dsimp only [error]
  linarith only [show 64 * ProbeEffectiveWindow.window T *
      ((d.factorial : ℝ)*2*(exp (-c*sqrt (log (ProbeEffectiveWindow.window T/2)/(2*(d : ℝ)))) +
        (d : ℝ)*log (ProbeEffectiveWindow.window T)*exp (-log (ProbeEffectiveWindow.window T)/2))) ≤
      ProbeEffectiveWindow.window T by linarith only [scale]]

theorem endpoint_errors {c : ℝ} {d n T : ℕ} (hc : 0 < c) (hT : 10 ≤ T) (hn : 0 < n) (nd : n ≤ 2*d)
    {a b mainA mainB count : ℝ}
    (upper : |a-mainA| ≤ ProbeEffectiveWindow.window T *
      exp (-c*sqrt (log (ProbeEffectiveWindow.window T)/(n : ℝ))))
    (lower : |b-mainB| ≤ (ProbeEffectiveWindow.window T/2) *
      exp (-c*sqrt (log (ProbeEffectiveWindow.window T/2)/(n : ℝ))))
    (trim : 0 ≤ a-b-count ∧ a-b-count ≤ (d : ℝ)*sqrt (ProbeEffectiveWindow.window T)*log (ProbeEffectiveWindow.window T)) :
    |count-(mainA-mainB)| ≤ error c d T := by
  let x := ProbeEffectiveWindow.window T
  let s := log (x/2)
  let e := exp (-c*sqrt (s/(2*(d : ℝ))))
  have hx : 0 < x := ProbeEffectiveWindow.window_pos T
  have hs : 0 ≤ s := (by positivity : (0 : ℝ) ≤ (T : ℝ)^8/4).trans (ProbeEffectiveWindow.log_half_window_lower T hT)
  have lelog : s ≤ log x := log_le_log (by positivity) (by linarith)
  have compare (z : ℝ) (hz : s ≤ z) : exp (-c*sqrt (z/(n : ℝ))) ≤ e := by
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
    apply sqrt_le_sqrt
    have nx : (n : ℝ) ≤ 2*(d : ℝ) := by exact_mod_cast nd
    exact (div_le_div_of_nonneg_left hs (by exact_mod_cast hn) nx).trans
      (div_le_div_of_nonneg_right hz (by positivity))
  have A := upper.trans (mul_le_mul_of_nonneg_left (compare _ lelog) hx.le)
  have B := lower.trans (mul_le_mul_of_nonneg_left (compare _ le_rfl) (by positivity))
  change |a-mainA| ≤ x*e at A
  change |b-mainB| ≤ x/2*e at B
  change 0 ≤ a-b-count ∧ a-b-count ≤ (d : ℝ)*sqrt x*log x at trim
  have sqrt_form : sqrt x = x * exp (-log x/2) := by
    calc
      sqrt x = exp (log (sqrt x)) := (exp_log (sqrt_pos.mpr hx)).symm
      _ = exp (log x/2) := by rw [log_sqrt hx.le]
      _ = exp (log x) * exp (-log x/2) := by rw [← exp_add]; congr 1; ring
      _ = x * exp (-log x/2) := by rw [exp_log hx]
  have eNonneg : 0 ≤ e := exp_nonneg _
  have auxNonneg : 0 ≤ (d : ℝ)*log x*exp (-log x/2) := by
    have : 0 ≤ log x := hs.trans lelog
    positivity
  rw [abs_le] at A B ⊢
  rw [sqrt_form] at trim
  have err : (3/2 : ℝ)*x*e + (d : ℝ)*(x*exp (-log x/2))*log x ≤ error c d T := by
    change _ ≤ 2*x*(e + (d : ℝ)*log x*exp (-log x/2))
    nlinarith only [mul_nonneg hx.le eNonneg, mul_nonneg hx.le auxNonneg]
  have extraNonneg : 0 ≤ (d : ℝ)*(x*exp (-log x/2))*log x := by
    have : 0 ≤ log x := hs.trans lelog
    positivity
  exact ⟨by linarith only [A.1, B.2, trim.2, err], by linarith only [A.2, B.1, trim.1, err, extraNonneg]⟩

end ProbePrintedWindow

#print axioms ProbePrintedWindow.smaller_than_window
#print axioms ProbePrintedWindow.endpoint_cutoff
#print axioms ProbePrintedWindow.endpoint_errors
#print axioms ProbePrintedWindow.margin
