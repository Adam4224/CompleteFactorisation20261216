module

public import BitProbePerron
public import RiemannJensen.Dedekind.ZetaLogDerivative

@[expose] public section

/-! Absolute convergence and geometric expansion of the Euler logarithmic derivative. -/
noncomputable section
namespace BitProbeEulerSum
open NumberField IsDedekindDomain ProbeActualPrimeSums BitProbePerron RiemannJensen
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "V" => HeightOneSpectrum (𝓞 K)

private theorem norm_gt_one (p : V) : 1 < (idealNorm p : ℝ) := by
  exact_mod_cast (show 1 < idealNorm p from two_le_absNorm_heightOne K p)

private theorem fiber {s : ℂ} (hs : 1 < s.re) (p : V) :
    HasSum (fun m : ℕ => coeff s (p,m)) (-dedekindPrimeLogDerivative K p s) := by
  let N := idealNorm p
  let z := (N : ℂ)^(-s)
  have nz : 0 < N := Nat.zero_lt_of_lt (two_le_absNorm_heightOne K p)
  have small : ‖z‖ < 1 := by
    rw [show z = (N : ℂ)^(-s) from rfl,Complex.norm_natCast_cpow_of_pos nz,Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (norm_gt_one p) (by linarith)
  have geom := (hasSum_geometric_of_norm_lt_one small).mul_left ((Real.log N : ℂ)*z)
  have value : (Real.log N : ℂ)*z*(1-z)⁻¹ = -dedekindPrimeLogDerivative K p s := by
    change _ = -(-Complex.log (N : ℂ) * z / (1-z))
    rw [← Complex.natCast_log,div_eq_mul_inv]
    ring
  rw [← value]
  refine geom.congr_fun ?_
  intro m
  change (Real.log N : ℂ) * ((N^(m+1) : ℕ) : ℂ)^(-s) = _
  rw [Nat.cast_pow,← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul,pow_succ]
  dsimp only [z]
  ring

private theorem coeff_norm {s : ℂ} (hs : s.re = 2) (q : V × ℕ) :
    ‖coeff s q‖ = (coeff 2 q).re := by
  have logpos := Real.log_nonneg (norm_gt_one q.1).le
  have realpow : (power q : ℂ)^(-(2:ℂ)) = (((power q : ℝ)^(-(2:ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg logpos,
    Complex.norm_natCast_cpow_of_pos (power_pos q),Complex.neg_re,hs,coeff,realpow,
    ← Complex.ofReal_mul,Complex.ofReal_re]

private theorem absolute {s : ℂ} (hs : s.re = 2) :
    Summable (coeff (K := K) s) := by
  have h2 : 1 < (2:ℂ).re := by norm_num
  have row (p : V) : HasSum (fun m : ℕ => ‖coeff s (p,m)‖)
      (-dedekindPrimeLogDerivative K p 2).re := by
    simp_rw [coeff_norm hs]
    exact Complex.hasSum_re (fiber h2 p)
  apply Summable.of_norm
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun p => (row p).summable,?_⟩
  exact (Complex.hasSum_re (hasSum_dedekindPrimeLogDerivative_eulerLog K h2).neg).summable.congr
    (fun p => (row p).tsum_eq.symm)

theorem series (K : Type) [Field K] [NumberField K] :
    sumOnRight K (fun s => -deriv (dedekindEulerLog K) s) := by
  intro s hs
  have gt : 1 < s.re := by linarith
  have sm := (absolute (K := K) hs).hasSum
  have grouped := sm.prod_fiberwise (g := fun p => -dedekindPrimeLogDerivative K p s) (fiber gt)
  have eq := grouped.unique (hasSum_dedekindPrimeLogDerivative_eulerLog K gt).neg
  rw [eq] at sm
  exact sm

end BitProbeEulerSum
#print axioms BitProbeEulerSum.series
