module
public import GenusQuarticCompletion
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Growth
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-! Astra 6.2. The genus-one Hadamard expansion of the actual absolute
Dedekind completion, indexed by its zero divisor with multiplicities. -/
namespace GenusQuarticHadamard

noncomputable section

open RiemannJensen Complex.Hadamard
open scoped Topology

variable (K : Type) [Field K] [NumberField K]

abbrev ZeroIndex := divisorZeroIndex₀ (entireDedekindXi K) Set.univ

abbrev zero (p : ZeroIndex K) : ℂ := divisorZeroIndex₀_val p

private theorem log_growth :
    ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖entireDedekindXi K z‖) ≤ C * (1 + ‖z‖) ^ (3 / 2 : ℝ) := by
  obtain ⟨c, hc⟩ := GenusQuarticCompletion.growth K
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    (entireDedekindXi_entire K).continuous.continuousOn
  let C := max (2 * max c 0 + 1) (max B 0)
  have cp : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C,cp,?_⟩
  intro z
  let U : ℝ := (1 + ‖z‖) ^ (3 / 2 : ℝ)
  have uone : 1 ≤ U := Real.one_le_rpow (by linarith [norm_nonneg z]) (by norm_num)
  by_cases hz : 2 ≤ ‖z‖
  · let A := 2 * max c 0 * U
    have a0 : 0 ≤ A := by dsimp [A]; positivity
    have est : Real.log ‖entireDedekindXi K z‖ ≤ A := by
      have n0 : 0 ≤ ‖z‖ := norm_nonneg _
      have log0 : 0 ≤ Real.log ‖z‖ := Real.log_nonneg (by linarith)
      have root := Real.log_le_rpow_div n0 (show 0 < (1 / 2 : ℝ) by norm_num)
      have pwr : ‖z‖ ^ (3 / 2 : ℝ) ≤ U :=
        Real.rpow_le_rpow n0 (by linarith) (by norm_num)
      calc
        _ ≤ c * ‖z‖ * Real.log ‖z‖ := hc z hz
        _ ≤ max c 0 * ‖z‖ * Real.log ‖z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) n0) log0
        _ ≤ max c 0 * ‖z‖ * (‖z‖ ^ (1 / 2 : ℝ) / (1 / 2)) :=
          mul_le_mul_of_nonneg_left root (by positivity)
        _ = 2 * max c 0 * ‖z‖ ^ (3 / 2 : ℝ) := by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith : 0 < ‖z‖),
            Real.rpow_one]
          ring
        _ ≤ A := mul_le_mul_of_nonneg_left pwr (by positivity)
    have ex : ‖entireDedekindXi K z‖ ≤ Real.exp A := by
      by_cases h : entireDedekindXi K z = 0
      · simp [h, (Real.exp_pos A).le]
      · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr h)).mp est
    have exp1 : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr a0
    have log2 : Real.log 2 ≤ 1 := by
      apply (Real.log_le_iff_le_exp (by norm_num)).mpr
      have h := Real.add_one_le_exp (1 : ℝ)
      norm_num at h
      exact h
    calc
      _ ≤ Real.log (2 * Real.exp A) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + A := by rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      _ ≤ 1 + A := by gcongr
      _ ≤ (2 * max c 0 + 1) * U := by dsimp [A]; nlinarith only [uone]
      _ ≤ C * U := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have mem : z ∈ Metric.closedBall (0 : ℂ) 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (le_of_not_ge hz)
    calc
      _ ≤ (1 + ‖entireDedekindXi K z‖) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = ‖entireDedekindXi K z‖ := by ring
      _ ≤ B := hB z mem
      _ ≤ C := (le_max_left B 0).trans (le_max_right _ _)
      _ ≤ C * U := le_mul_of_one_le_right cp.le uone

private theorem floor_three_halves : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
  apply (Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr
  norm_num

theorem summable_inv_square : Summable (fun p : ZeroIndex K => ‖zero K p‖⁻¹ ^ (2 : ℕ)) := by
  simpa only [floor_three_halves, Nat.reduceAdd] using
    (summable_norm_inv_pow_divisorZeroIndex₀_of_growth (ρ := (3 / 2 : ℝ)) (by norm_num)
      (entireDedekindXi_entire K) ⟨0, (GenusQuarticCompletion.endpoints K).1⟩ (log_growth K))

theorem factorization :
    ∃ P : Polynomial ℂ, P.degree ≤ 1 ∧ ∀ z : ℂ,
      entireDedekindXi K z = Complex.exp (P.eval z) * divisorCanonicalProduct 1 (entireDedekindXi K) Set.univ z := by
  obtain ⟨P, hp, hfac⟩ := hadamard_factorization_of_growth (ρ := (3 / 2 : ℝ)) (by norm_num)
    (entireDedekindXi_entire K) ⟨0, (GenusQuarticCompletion.endpoints K).1⟩ (log_growth K)
  have at0 : analyticOrderNatAt (entireDedekindXi K) 0 = 0 := by
    by_contra h
    exact (GenusQuarticCompletion.endpoints K).1 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  exact ⟨P, by simpa only [floor_three_halves, Nat.cast_one] using hp,
    fun z => by simpa only [at0, pow_zero, mul_one, floor_three_halves] using hfac z⟩

theorem zero_at_index (p : ZeroIndex K) : entireDedekindXi K (zero K p) = 0 := by
  by_contra h
  have an : AnalyticAt ℂ (entireDedekindXi K) (zero K p) :=
    (entireDedekindXi_entire K).analyticAt _
  have mer : MeromorphicOn (entireDedekindXi K) Set.univ := fun z _ =>
    ((entireDedekindXi_entire K).analyticAt z).meromorphicAt
  have divisor := divisorZeroIndex₀_val_mem_divisor_support p
  rw [mer.divisor_apply (Set.mem_univ _)] at divisor
  rw [an.meromorphicOrderAt_eq, an.analyticOrderAt_eq_zero.mpr h] at divisor
  simp at divisor

/-- The regularized, absolutely summable logarithmic derivative on the
entire multiplicity divisor, with one constant independent of evaluation. -/
theorem logDeriv_hasSum :
    ∃ B : ℂ, ∀ z : ℂ, entireDedekindXi K z ≠ 0 →
      HasSum (fun p : ZeroIndex K => 1 / (z - zero K p) + 1 / zero K p)
        (logDeriv (entireDedekindXi K) z - B) := by
  obtain ⟨P, hp, hfac⟩ := factorization K
  have hpd : P.derivative.degree ≤ 0 := by
    have hpn : P.natDegree ≤ 1 := Polynomial.natDegree_le_of_degree_le (by simpa using hp)
    have hd : P.derivative.natDegree ≤ 0 := (Polynomial.natDegree_derivative_le P).trans (by omega)
    simpa using Polynomial.degree_le_of_natDegree_le hd
  let B := P.derivative.coeff 0
  have pder : P.derivative = Polynomial.C B := Polynomial.eq_C_of_degree_le_zero hpd
  refine ⟨B, ?_⟩
  intro z hz
  have notIndex (p : ZeroIndex K) : z ≠ zero K p := by
    intro eq
    apply hz
    rw [eq]
    exact zero_at_index K p
  have sum := summable_inv_square K
  have terms := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq sum notIndex
  let G := divisorCanonicalProduct 1 (entireDedekindXi K) Set.univ
  have eq : entireDedekindXi K = fun w => Complex.exp (P.eval w) * G w := funext hfac
  have expd : DifferentiableAt ℂ (fun w => Complex.exp (P.eval w)) z :=
    ((Complex.hasDerivAt_exp (P.eval z)).comp z (P.hasDerivAt z)).differentiableAt
  have pz : G z ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 (entireDedekindXi K) sum notIndex
  have gd : DifferentiableAt ℂ G z :=
    differentiableAt_divisorCanonicalProduct_univ 1 (entireDedekindXi K) sum z
  have point : logDeriv (entireDedekindXi K) z = B +
      ∑' p : ZeroIndex K, (1 / (z - zero K p) + 1 / zero K p) := by
    calc
      logDeriv (entireDedekindXi K) z =
          logDeriv (fun w => Complex.exp (P.eval w) * G w) z := congrArg (fun f => logDeriv f z) eq
      _ = logDeriv (fun w => Complex.exp (P.eval w)) z + logDeriv G z :=
        logDeriv_mul (f := fun w => Complex.exp (P.eval w)) (g := G)
          z (Complex.exp_ne_zero _) pz expd gd
      _ = B + logDeriv G z := by rw [Polynomial.logDeriv_exp_eval, pder, Polynomial.eval_C]
      _ = _ := congrArg (B + ·) (logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne sum notIndex)
  convert terms.hasSum using 1
  rw [point]
  ring

end
end GenusQuarticHadamard

#print axioms GenusQuarticHadamard.logDeriv_hasSum
