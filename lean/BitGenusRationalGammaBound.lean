module

public import BitGenusAnalyticStarkScalars

@[expose] public section

/-! Astra 6.2. A bound for the real rational completion from a zeta estimate. -/
noncomputable section
namespace BitGenusRationalGammaBound

open scoped BigOperators

def xi (s Z : ℝ) : ℝ :=
  s*(s-1)*Real.pi^(-s/2)*(Real.Gamma (s/2)/2)*Z

private theorem gamma_bound {s : ℝ} (hs : 1 < s) (small : s ≤ 3) :
    Real.Gamma (1+s/2) ≤
      (Real.sqrt Real.pi/2) * Real.exp ((s-1)/2 * Real.log (3/2)) := by
  let u := (s-1)/2
  have u0 : 0 ≤ u := by dsimp [u]; linarith only [hs]
  have u1 : u ≤ 1 := by dsimp [u]; linarith only [small]
  have h := Real.convexOn_log_Gamma.2
    (show (3/2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (5/2:ℝ) ∈ Set.Ioi 0 by norm_num)
    (sub_nonneg.mpr u1) u0 (sub_add_cancel 1 u)
  change Real.log (Real.Gamma ((1-u)*(3/2)+u*(5/2))) ≤
    (1-u)*Real.log (Real.Gamma (3/2))+u*Real.log (Real.Gamma (5/2)) at h
  have c : Real.Gamma (3/2:ℝ) = Real.sqrt Real.pi/2 := by
    rw [show (3/2:ℝ)=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have e : Real.Gamma (5/2:ℝ) = (3/2)*Real.Gamma (3/2) := by
    rw [show (5/2:ℝ)=3/2+1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [show (1-u)*(3/2)+u*(5/2)=1+s/2 by dsimp [u]; ring, e,
    Real.log_mul (by norm_num) (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2)).ne'] at h
  have h' : Real.log (Real.Gamma (1+s/2)) ≤
      Real.log (Real.Gamma (3/2)) + u*Real.log (3/2) := by
    convert h using 1
    ring
  have he := Real.exp_le_exp.mpr h'
  rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith only [hs])), Real.exp_add,
    Real.exp_log (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<3/2)), c] at he
  exact he

private theorem log_ratio :
    Real.log (3/2:ℝ) - Real.log Real.pi ≤ -(2/3:ℝ) := by
  have hp := Real.log_le_log (by norm_num : (0:ℝ)<3) Real.pi_gt_three.le
  rw [show (3:ℝ)=(3/2)*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at hp
  have htwo : (2/3:ℝ) ≤ Real.log 2 :=
    (by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  linarith only [hp,htwo]

private theorem quadratic_le {t : ℝ} (ht : 0 ≤ t) :
    (1+(5/6:ℝ)*t)^2 ≤ (1+t)*Real.exp (2*t/3) := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2*t/3 by positivity) 3
  have hE : 1+2*t/3+2*t^2/9 ≤ Real.exp (2*t/3) := by
    convert h using 1
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  calc
    _ ≤ (1+t)*(1+2*t/3+2*t^2/9) := by
      have cube : 0 ≤ t^3 := pow_nonneg ht _
      nlinarith only [sq_nonneg t,cube]
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

theorem xi_sq_le {s Z : ℝ} (hs : 1 < s) (small : s ≤ 3) (z0 : 0 ≤ Z)
    (z : (s-1)*Z ≤ 1+(5/6:ℝ)*(s-1)) :
    xi s Z ^ 2 ≤ s/4 := by
  let t := s-1
  let A := 1+(5/6:ℝ)*t
  have ht : 0 ≤ t := sub_nonneg.mpr hs.le
  have zp : 0 ≤ t*Z := mul_nonneg ht z0
  have Ac : 0 ≤ A := by dsimp [A]; positivity
  have sp : 0 < s := zero_lt_one.trans hs
  have gamma : Real.Gamma (1+s/2) = (s/2)*Real.Gamma (s/2) := by
    rw [add_comm, Real.Gamma_add_one (show s/2 ≠ 0 by linarith only [sp])]
  have start : xi s Z = Real.Gamma (1+s/2)*Real.exp (-s/2*Real.log Real.pi)*(t*Z) := by
    rw [xi, Real.rpow_def_of_pos Real.pi_pos, gamma]
    dsimp [t]
    ring
  have sqroot : Real.sqrt Real.pi = Real.exp (Real.log Real.pi/2) := by
    rw [← Real.log_sqrt Real.pi_pos.le, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)]
  have coeff :
      (Real.sqrt Real.pi/2) * Real.exp (t/2*Real.log (3/2)) *
        Real.exp (-s/2*Real.log Real.pi) =
      (1/2)*Real.exp (t/2*(Real.log (3/2)-Real.log Real.pi)) := by
    rw [sqroot]
    calc
      _ = (1/2) * (Real.exp (Real.log Real.pi/2) *
          (Real.exp (t/2*Real.log (3/2)) * Real.exp (-s/2*Real.log Real.pi))) := by ring
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        congr 1
        dsimp [t]
        ring
  have eg : Real.exp (t/2*(Real.log (3/2)-Real.log Real.pi)) ≤ Real.exp (-t/3) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left log_ratio (show 0 ≤ t/2 by positivity)
    exact hh.trans_eq (by ring)
  have xi0 : 0 ≤ xi s Z := by
    rw [start]
    exact mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith only [hs])).le
      (Real.exp_pos _).le) zp
  have hb : xi s Z ≤ (1/2)*Real.exp (-t/3)*A := by
    rw [start]
    calc
      _ ≤ ((Real.sqrt Real.pi/2)*Real.exp (t/2*Real.log (3/2)) *
          Real.exp (-s/2*Real.log Real.pi))*A :=
        mul_le_mul (mul_le_mul_of_nonneg_right (gamma_bound hs small) (Real.exp_pos _).le)
          z zp (by positivity)
      _ ≤ _ := by
        rw [coeff]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eg (by norm_num)) Ac
  have expcancel : Real.exp (-t/3)^2*Real.exp (2*t/3) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    convert Real.exp_zero using 1
    push_cast
    ring
  calc
    xi s Z ^ 2 ≤ ((1/2)*Real.exp (-t/3)*A)^2 := pow_le_pow_left₀ xi0 hb 2
    _ = (1/4)*Real.exp (-t/3)^2*A^2 := by ring
    _ ≤ (1/4)*Real.exp (-t/3)^2*((1+t)*Real.exp (2*t/3)) :=
      mul_le_mul_of_nonneg_left (quadratic_le ht) (by positivity)
    _ = (1/4)*(1+t)*(Real.exp (-t/3)^2*Real.exp (2*t/3)) := by ring
    _ = s/4 := by
      rw [expcancel]
      dsimp [t]
      ring

end BitGenusRationalGammaBound

set_option linter.hashCommand false in
#print axioms BitGenusRationalGammaBound.xi_sq_le
