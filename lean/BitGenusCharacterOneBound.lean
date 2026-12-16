module

public import BitGenusCharacterPartialSums
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Astra 6.2. Integrate the two bounds for the character staircase at
one, with the breakpoint at half the modulus. -/

noncomputable section
namespace BitGenusCharacterOneBound

open Set Filter MeasureTheory
set_option maxHeartbeats 1200000

theorem continued_norm_le {q : ℕ} (hq : 3 ≤ q) (χ : CharacterPhases.Character q)
    (non : χ ≠ 1) : ‖CharacterAbel.continued χ 1‖ ≤ 1 + Real.log ((q : ℝ) / 2) := by
  let a : ℝ := (q : ℝ) / 2
  let A : ℝ → ℂ := AbelStairs.stairs ((χ ·) : ℕ → ℂ)
  let F (x : ℝ) : ℂ := (x : ℂ) ^ (-(1 : ℂ) - 1) * A x
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have qpos : 0 < q := by omega
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have hap : 0 < a := zero_lt_one.trans_le ha
  have measurableA : Measurable A := AbelStairs.measurable ((χ ·) : ℕ → ℂ)
  have boundedA (x : ℝ) (_hx : 1 < x) : ‖A x‖ ≤ (q : ℝ) :=
    CharacterAbel.bounded qpos χ non x
  have fi := AbelKernel.integrable (A := A) (C := (q : ℝ)) (s := (1 : ℂ))
    measurableA boundedA (show 0 < (1 : ℂ).re from zero_lt_one)
  have firstIncl : Ioc (1 : ℝ) a ⊆ Ioi 1 := fun _ hx => hx.1
  have tailIncl : Ioi a ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi ha
  have dj : Disjoint (Ioc (1 : ℝ) a) (Ioi a) :=
    Set.disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hx.2) hy
  have normF (x : ℝ) (hx : 1 < x) : ‖F x‖ = x ^ (-(2 : ℝ)) * ‖A x‖ := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
    norm_num [Complex.sub_re, Complex.neg_re]
  have headIntegrable : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (1 : ℝ) a) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp
    apply intervalIntegral.intervalIntegrable_inv (f := fun x : ℝ => x) _ continuousOn_id
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact (zero_lt_one.trans_le hx.1).ne'
  have head : ‖∫ x in Ioc (1 : ℝ) a, F x‖ ≤ Real.log a := by
    have value : (∫ x in Ioc (1 : ℝ) a, x⁻¹) = Real.log a := by
      rw [← intervalIntegral.integral_of_le ha, integral_inv_of_pos zero_lt_one hap, div_one]
    rw [← value]
    apply norm_integral_le_of_norm_le headIntegrable
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    apply ae_of_all
    intro x hx
    have pos : 0 < x := zero_lt_one.trans hx.1
    rw [normF x hx.1]
    have b : ‖A x‖ ≤ x := (BitGenusCharacterPartialSums.bound qpos χ non hx.1.le).trans (min_le_left _ _)
    calc
      _ ≤ x ^ (-(2 : ℝ)) * x := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg pos.le _)
      _ = x⁻¹ := by
        rw [Real.rpow_neg pos.le, Real.rpow_two]
        field_simp [pos.ne']
  have ht : (-2 : ℝ) < -1 := by norm_num
  have tail : ‖∫ x in Ioi a, F x‖ ≤ 1 := by
    have value : (∫ x in Ioi a, a * x ^ (-(2 : ℝ))) = 1 := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt ht hap]
      norm_num only [show -(2 : ℝ) + 1 = -1 by norm_num, div_neg, div_one, neg_neg, Real.rpow_neg_one]
      exact mul_inv_cancel₀ hap.ne'
    rw [← value]
    apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt ht hap).const_mul a)
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply ae_of_all
    intro x hx
    have h1 : 1 < x := ha.trans_lt hx
    rw [normF x h1, mul_comm a]
    exact mul_le_mul_of_nonneg_left
      ((BitGenusCharacterPartialSums.bound qpos χ non h1.le).trans (min_le_right _ _))
      (Real.rpow_nonneg (zero_lt_one.trans h1).le _)
  unfold CharacterAbel.continued AbelKernel.transform
  simp only [one_mul]
  change ‖∫ x in Ioi (1 : ℝ), F x‖ ≤ 1 + Real.log a
  rw [← Ioc_union_Ioi_eq_Ioi ha, setIntegral_union dj measurableSet_Ioi (fi.mono_set firstIncl)
    (fi.mono_set tailIncl)]
  apply (norm_add_le _ _).trans
  linarith only [head, tail]

theorem logarithmic_bound {q : ℕ} (hq : 3 ≤ q) :
    1 + Real.log ((q : ℝ) / 2) ≤ Real.exp 1 / 2 * Real.log (q : ℝ) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have qp : 0 < (q : ℝ) := by linarith
  have lower : (2 / 3 : ℝ) ≤ Real.log 2 :=
    (by norm_num : (2 / 3 : ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le
  have expLower : (8 / 3 : ℝ) ≤ Real.exp 1 :=
    (by norm_num : (8 / 3 : ℝ) ≤ 2.7182818283).trans Real.exp_one_gt_d9.le
  have expUpper : Real.exp 1 ≤ (q : ℝ) :=
    (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans hq'
  have logLower : 1 ≤ Real.log (q : ℝ) := by
    rw [← Real.log_exp 1]
    exact (Real.log_le_log_iff (Real.exp_pos _) qp).2 expUpper
  rw [Real.log_div qp.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  nlinarith only [lower, mul_nonneg (show 0 ≤ Real.exp 1 / 2 - 4 / 3 by linarith only [expLower])
    (show 0 ≤ Real.log (q : ℝ) by linarith only [logLower]), logLower]

theorem actual {q : ℕ} (hq : 3 ≤ q) (χ : CharacterPhases.Character q) (non : χ ≠ 1) :
    ‖CharacterAbel.continued χ 1‖ ≤ Real.exp 1 / 2 * Real.log (q : ℝ) :=
  (continued_norm_le hq χ non).trans (logarithmic_bound hq)

end BitGenusCharacterOneBound

set_option linter.hashCommand false in
#print axioms BitGenusCharacterOneBound.actual
