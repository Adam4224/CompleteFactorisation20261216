module

public import IntegerInputScales

@[expose] public section

/-! Translate the scale used throughout the schedule estimates into
the product of powers in the final asymptotic statement. -/
noncomputable section
namespace BitZDenominator
open Filter Real IntegerInputScales

theorem scale :
    ∀ᶠ N : ℕ in atTop,
      H N = (log (N:ℝ))^(1/3:ℝ)*(log (log (N:ℝ)))^(2/3:ℝ) := by
  filter_upwards [geometry,eventually_gt_atTop (1:ℕ)] with N h big
  have one : (1:ℝ)<N := by exact_mod_cast big
  have pos : 0 < lam N := zero_lt_one.trans_le h.2.1
  change (log (N:ℝ)/lam N)^(1/3:ℝ)*lam N =
    (log (N:ℝ))^(1/3:ℝ)*(lam N)^(2/3:ℝ)
  rw [Real.div_rpow (Real.log_pos one).le pos.le,div_mul_eq_mul_div]
  apply (div_eq_iff (Real.rpow_pos_of_pos pos (1/3:ℝ)).ne').mpr
  rw [mul_assoc,←Real.rpow_add pos,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]

theorem transfer (f : ℕ → ℝ) :
    limsup (fun N : ℕ => f N / ((log (N:ℝ))^(1/3:ℝ)*(log (log (N:ℝ)))^(2/3:ℝ))) atTop =
    limsup (fun N : ℕ => f N / H N) atTop := by
  apply Filter.limsup_congr
  filter_upwards [scale] with N h
  rw [h]

theorem printed {f : ℕ → ℝ} {c : ℝ} (h : limsup (fun N : ℕ => f N / H N) atTop ≤ c) :
    limsup (fun N : ℕ => f N / ((log (N:ℝ))^(1/3:ℝ)*(log (log (N:ℝ)))^(2/3:ℝ))) atTop ≤ c :=
  (transfer f).trans_le h

end BitZDenominator
#print axioms BitZDenominator.printed
