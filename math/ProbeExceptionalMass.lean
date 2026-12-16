module

public import ProbePrintedWindow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Astra 6.2. The exceptional-zero endpoint term, its dyadic integral
and the effective lower bound for the total main term. -/

noncomputable section
namespace ProbeExceptionalMass
open Real Set

abbrev Zero := {β : ℝ // 0 < β ∧ β < 1}

def value (β : Option Zero) (x : ℝ) : ℝ :=
  match β with
  | none => 0
  | some b => x ^ (b : ℝ) / (b : ℝ)

def mass (β : Option Zero) (x : ℝ) : ℝ := value β x - value β (x/2)

theorem mass_eq_integral (b : Zero) (x : ℝ) :
    mass (some b) x = ∫ t in (x/2)..x, t ^ ((b : ℝ)-1) := by
  rw [integral_rpow (Or.inl (by linarith only [b.property.1])), sub_add_cancel]
  simp only [mass, value, sub_div]

theorem mass_nonneg (β : Option Zero) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mass β x := by
  cases β with
  | none => simp [mass, value]
  | some b =>
    rw [mass_eq_integral]
    apply intervalIntegral.integral_nonneg (by linarith)
    exact fun t ht => rpow_nonneg ((by positivity : 0 ≤ x/2).trans ht.1) _

theorem mass_upper (b : Zero) {x : ℝ} (hx : 0 < x) :
    mass (some b) x ≤ x/2 * exp (-(log (x/2) * (1-(b : ℝ)))) := by
  rw [mass_eq_integral]
  have h := intervalIntegral.integral_mono_on (a := x/2) (b := x) (by linarith)
    (intervalIntegral.intervalIntegrable_rpow' (by linarith only [b.property.1] : -1 < (b : ℝ)-1))
    (intervalIntegrable_const (c := (x/2)^((b : ℝ)-1))) (by
      intro t ht
      exact rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith only [b.property.2]))
  rw [intervalIntegral.integral_const, smul_eq_mul, show x-x/2 = x/2 by ring,
    rpow_def_of_pos (by positivity : 0 < x/2)] at h
  convert h using 3; ring

theorem mass_lower_main (β : Option Zero) {T d : ℕ} (hT : 10 ≤ T)
    (stark : ∀ b : Zero, β = some b → 1/(4*(d.factorial : ℝ)*(T : ℝ)) ≤ 1-(b : ℝ)) :
    ProbeEffectiveWindow.window T / (4*(d.factorial : ℝ)) ≤
      ProbeEffectiveWindow.window T/2 - mass β (ProbeEffectiveWindow.window T) := by
  let x := ProbeEffectiveWindow.window T
  have hx := ProbeEffectiveWindow.window_pos T
  have pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have ten : (10 : ℝ) ≤ T := by exact_mod_cast hT
  have fac : (1 : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  cases β with
  | none =>
    simp only [mass, value, sub_self, sub_zero]
    exact div_le_div_of_nonneg_left hx.le (by norm_num) (by linarith)
  | some b =>
    have pow : (16 : ℝ) ≤ (T : ℝ)^7 := (by norm_num : (16 : ℝ) ≤ (10:ℝ)^7).trans
      (pow_le_pow_left₀ (by norm_num) ten _)
    have ts : 4*(T : ℝ) ≤ log (x/2) := by
      apply le_trans _ (ProbeEffectiveWindow.log_half_window_lower T hT)
      nlinarith only [mul_le_mul_of_nonneg_right pow pos.le]
    exact ProbeEffectiveWindow.stark_main_lower hx.le fac pos ts (stark b rfl) (mass_upper b hx)

end ProbeExceptionalMass

#print axioms ProbeExceptionalMass.mass_eq_integral
#print axioms ProbeExceptionalMass.mass_upper
#print axioms ProbeExceptionalMass.mass_lower_main
