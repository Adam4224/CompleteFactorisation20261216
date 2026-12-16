module

public import QuadraticProbeMass
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Astra 6.2. Uniform explicit numerical thresholds for the printed
dyadic probe window, after inserting the absolute analytic constants. -/

noncomputable section
namespace ProbeEffectiveWindow
open Real

def window (T : ℕ) : ℝ := 2 ^ (T^8)

def threshold (c C : ℝ) : ℕ := ⌈max 10 (max (2 / c) (256 * C))⌉₊

theorem window_pos (T : ℕ) : 0 < window T := by unfold window; positivity

theorem log_window (T : ℕ) : log (window T) = (T : ℝ)^8 * log 2 := by
  rw [window, log_pow, Nat.cast_pow]

private theorem logtwo : (1/2 : ℝ) ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have h := log_le_sub_one_of_pos (by norm_num : 0 < (2⁻¹ : ℝ))
    rw [log_inv] at h
    norm_num at h
    linarith
  · exact (log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))).trans (by norm_num)

theorem log_half_window_lower (T : ℕ) (hT : 10 ≤ T) :
    (T : ℝ)^8 / 4 ≤ log (window T / 2) := by
  rw [log_div (window_pos T).ne' (by norm_num), log_window]
  have tr : (10 : ℝ) ≤ T := by exact_mod_cast hT
  have hpow : (2 : ℝ) ≤ (T : ℝ)^8 := by
    calc
      (2 : ℝ) ≤ 10^8 := by norm_num
      _ ≤ (T : ℝ)^8 := pow_le_pow_left₀ (by norm_num) tr _
  have mult := mul_le_mul_of_nonneg_left logtwo.1 (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ (T : ℝ)^8))
  nlinarith only [hpow, mult]

theorem lo_threshold (T n : ℕ) (hT : 10 ≤ T) (degree : n ≤ 2*T) {logDisc : ℝ}
    (nz : 0 ≤ logDisc) (bound : logDisc ≤ T) :
    4 * (n : ℝ) * logDisc^2 ≤ log (window T / 2) := by
  have Td : (10 : ℝ) ≤ T := by exact_mod_cast hT
  have nd : (n : ℝ) ≤ 2*(T : ℝ) := by exact_mod_cast degree
  calc
    4 * (n : ℝ) * logDisc^2 ≤ 4 * (2*(T : ℝ)) * (T : ℝ)^2 := by gcongr
    _ ≤ (T : ℝ)^8 / 4 := by
      have h : (32 : ℝ) ≤ (T : ℝ)^5 :=
        (by norm_num : (32 : ℝ) ≤ 10^5).trans (pow_le_pow_left₀ (by norm_num) Td _)
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (T : ℝ)^3 by positivity)]
    _ ≤ log (window T / 2) := log_half_window_lower T hT

private theorem fact_log_bound {d T : ℕ} (hd : 0 < d) (dT : d ≤ T) :
    (d.factorial : ℝ) ≤ exp ((T : ℝ)^2) := by
  have tr : (d : ℝ) ≤ T := by exact_mod_cast dT
  have dpos : (0 : ℝ) < d := by exact_mod_cast hd
  have tpos : (0 : ℝ) < T := dpos.trans_le tr
  have fac : (d.factorial : ℝ) ≤ (d : ℝ)^d := by
    exact_mod_cast Nat.factorial_le_pow d
  calc
    (d.factorial : ℝ) ≤ (d : ℝ)^d := fac
    _ = exp (d * log d) := by rw [exp_nat_mul, exp_log dpos]
    _ ≤ exp ((T : ℝ)^2) := by
      apply exp_le_exp.mpr
      have ld := (log_le_sub_one_of_pos dpos).trans (by linarith : (d : ℝ)-1 ≤ T)
      have prod := mul_le_mul ld tr (by positivity : (0 : ℝ) ≤ d) tpos.le
      nlinarith only [prod]

private theorem abs_error_small {T d : ℕ} (hT : 10 ≤ T) (hd : 0 < d) (dT : d ≤ T)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (tc : 2 / c ≤ T) (tC : 256 * C ≤ T) :
    ((d.factorial : ℝ) *
      C * (exp (-c * sqrt (log (window T / 2) / (2*(d : ℝ)))) +
        (d : ℝ) * log (window T) * exp (-log (window T) / 2))) ≤ 1/64 := by
  let t : ℝ := T
  have ten : 10 ≤ t := by change (10 : ℝ) ≤ (T : ℝ); exact_mod_cast hT
  have tp : 0 < t := by linarith
  have dr : (d : ℝ) ≤ t := by change (d : ℝ) ≤ (T : ℝ); exact_mod_cast dT
  have sq : t^3 ≤ sqrt (log (window T / 2) / (2*(d : ℝ))) := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ (show 0 < 2*(d : ℝ) by positivity)).mpr
    calc
      (t^3)^2 * (2*(d : ℝ)) ≤ (t^3)^2 * (2*t) := by gcongr
      _ ≤ t^8 / 4 := by
        have ht : 8 ≤ t := by linarith
        have hp : 0 ≤ t^7 := by positivity
        have hprod := mul_le_mul_of_nonneg_left ht hp
        nlinarith only [hprod]
      _ ≤ log (window T / 2) := log_half_window_lower T hT
  have cT : 2 ≤ c*t := by
    have h := (div_le_iff₀ hc).mp tc
    linarith only [h]
  have fac := fact_log_bound hd dT
  have first : (d.factorial : ℝ) * exp (-c * sqrt (log (window T / 2) / (2*(d : ℝ))))
      ≤ exp (-t^2) := by
    calc
      _ ≤ exp (t^2) * exp (-c*t^3) := by
        exact mul_le_mul fac (exp_le_exp.mpr (mul_le_mul_of_nonpos_left sq (neg_nonpos.mpr hc.le)))
          (by positivity) (by positivity)
      _ = exp (t^2-c*t^3) := by rw [← exp_add]; ring_nf
      _ ≤ exp (-t^2) := exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right cT (show 0 ≤ t^2 by positivity)])
  have log_bounds : t^8/2 ≤ log (window T) ∧ log (window T) ≤ t^8 := by
    rw [log_window]
    exact ⟨by
      have h := mul_le_mul_of_nonneg_left logtwo.1 (show 0 ≤ t^8 by positivity)
      linarith only [h], by
      have h := mul_le_mul_of_nonneg_left logtwo.2 (show 0 ≤ t^8 by positivity)
      linarith only [h]⟩
  have dt : (d : ℝ) ≤ exp t := dr.trans ((by linarith : t ≤ t+1).trans (add_one_le_exp _))
  have lt : log (window T) ≤ exp (8*t) := by
    apply log_bounds.2.trans
    have texp := (show t ≤ t+1 by linarith).trans (add_one_le_exp t)
    rw [show (8*t) = (8 : ℕ) * t by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ tp.le texp _
  have second : (d.factorial : ℝ) * ((d : ℝ) * log (window T) * exp (-log (window T) / 2))
      ≤ exp (-t^2) := by
    calc
      _ ≤ exp (t^2) * (exp t * exp (8*t) * exp (-log (window T)/2)) := by
        have lpos : 0 ≤ log (window T) := log_bounds.1.trans' (by positivity)
        have scale := mul_le_mul dt lt lpos (exp_nonneg t)
        exact mul_le_mul fac (mul_le_mul_of_nonneg_right scale (exp_nonneg _))
          (by positivity) (by positivity)
      _ = exp (t^2+9*t-log (window T)/2) := by simp only [← exp_add]; ring_nf
      _ ≤ exp (-t^2) := by
        apply exp_le_exp.mpr
        have power : (12 : ℝ) ≤ t^6 :=
          (by norm_num : (12 : ℝ) ≤ 10^6).trans (pow_le_pow_left₀ (by norm_num) ten _)
        have quad := mul_le_mul_of_nonneg_right power (show 0 ≤ t^2 by positivity)
        have nine := mul_le_mul_of_nonneg_right (show (9 : ℝ) ≤ t by linarith) tp.le
        linarith only [show 12*t^2 ≤ t^8 by nlinarith only [quad], log_bounds.1,
          show 9*t ≤ t^2 by nlinarith only [nine]]
  have inv : exp (-t^2) ≤ 1/t := by
    rw [exp_neg, ← one_div]
    apply one_div_le_one_div_of_le tp
    have ht : t ≤ t^2 + 1 := by nlinarith only [ten, sq_nonneg (t-1/2)]
    exact ht.trans (add_one_le_exp _)
  have err := mul_le_mul_of_nonneg_left (add_le_add (first.trans inv) (second.trans inv)) hC
  have ct : C * (1/t + 1/t) ≤ 1/64 := by
    rw [← add_div, ← mul_div_assoc]
    apply (div_le_iff₀ tp).mpr
    change 256 * C ≤ t at tC
    linarith only [tC, hC]
  calc
    _ = C * ((d.factorial : ℝ) * exp (-c * sqrt (log (window T / 2) / (2*(d : ℝ)))) +
        (d.factorial : ℝ) * ((d : ℝ) * log (window T) * exp (-log (window T) / 2))) := by ring
    _ ≤ _ := err.trans ct

theorem error_below_margin {T d : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (large : threshold c C ≤ T) (hd : 0 < d) (dT : d ≤ T) :
    (d.factorial : ℝ) * C *
      (exp (-c * sqrt (log (window T / 2) / (2*(d : ℝ)))) +
        (d : ℝ) * log (window T) * exp (-log (window T) / 2)) ≤ 1/64 := by
  have h : max (10 : ℝ) (max (2/c) (256*C)) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast large)
  obtain ⟨h10, h⟩ := max_le_iff.mp h
  obtain ⟨tc, tC⟩ := max_le_iff.mp h
  exact abs_error_small (by exact_mod_cast h10) hd dT hc hC tc tC

/-- A factorial-gap exceptional zero may deplete the total main term.
The same denominator still gives a uniform lower bound. -/
theorem stark_main_lower {X D T s gap I : ℝ}
    (x : 0 ≤ X) (D1 : 1 ≤ D) (T0 : 0 < T) (sT : 4*T ≤ s)
    (stark : 1/(4*D*T) ≤ gap) (exceptional : I ≤ X/2 * exp (-(s*gap))) :
    X/(4*D) ≤ X/2-I := by
  have D0 : 0 < D := zero_lt_one.trans_le D1
  have s0 : 0 ≤ s := (by positivity : (0 : ℝ) ≤ 4*T).trans sT
  have gain : 1/D ≤ s*gap := by
    calc
      _ = 4*T * (1/(4*D*T)) := by field_simp <;> ring
      _ ≤ s * (1/(4*D*T)) := mul_le_mul_of_nonneg_right sT (by positivity)
      _ ≤ s * gap := mul_le_mul_of_nonneg_left stark s0
  have exp_gain := (add_le_add_left gain 1).trans (add_one_le_exp (s*gap))
  have ratio : exp (-(s*gap)) ≤ D/(D+1) := by
    rw [exp_neg, ← one_div]
    apply (div_le_div_iff₀ (exp_pos _) (by positivity : 0 < D+1)).mpr
    have eq := mul_le_mul_of_nonneg_left exp_gain D0.le
    have one : D*(1/D) = 1 := by field_simp
    rw [mul_add, one, mul_one] at eq
    linarith only [eq]
  calc
    _ ≤ X/(2*(D+1)) := div_le_div_of_nonneg_left x (by positivity) (by linarith)
    _ = X/2-X/2 * (D/(D+1)) := by field_simp <;> ring
    _ ≤ X/2-I := by linarith only [exceptional,
      mul_le_mul_of_nonneg_left ratio (by positivity : 0 ≤ X/2)]

end ProbeEffectiveWindow

#print axioms ProbeEffectiveWindow.lo_threshold
#print axioms ProbeEffectiveWindow.error_below_margin
#print axioms ProbeEffectiveWindow.stark_main_lower
