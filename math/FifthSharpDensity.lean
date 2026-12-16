module

public import FifthOwnRawSearch

@[expose] public section

/-! Astra 6.2. Leading exponential density price for printed bit schedules. -/
noncomputable section
namespace FifthSharpDensity
open Filter Real FifthOwnRationalPopulation FifthWindowCase IntegerInputScales
open scoped Topology Classical

theorem overhead (k ε : ℝ) (ep : 0<ε) : ∀ᶠ N : ℕ in atTop,
    k+log (lam N)≤ε*lam N := by
  have small : Tendsto (fun N : ℕ => log (lam N)/lam N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp lamTop
  have fixed : Tendsto (fun N : ℕ => k/lam N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using lamTop.inv_tendsto_atTop.const_mul k
  have both : Tendsto (fun N : ℕ => (k+log (lam N))/lam N) atTop (𝓝 0) := by
    simpa only [add_div,add_zero] using fixed.add small
  filter_upwards [both.eventually (gt_mem_nhds ep),geometry] with N cost geo
  exact (div_le_iff₀ (zero_lt_one.trans_le geo.2.1)).mp cost.le

theorem indexLog (N : ℕ) (g : 1≤D N) (l : 1≤lam N) : log (rootScale N)≤lam N/3 := by
  have lp := zero_lt_one.trans_le l
  have dp := zero_lt_one.trans_le g
  have pos : 0<log (N:ℝ) := by
    have v : D N*lam N=log (N:ℝ) := div_mul_cancel₀ _ lp.ne'
    exact v ▸ mul_pos dp lp
  rw [rootScale,log_rpow dp,D,log_div pos.ne' lp.ne']
  change 1/3*(lam N-log (lam N))≤lam N/3
  linarith only [log_nonneg l]

theorem fromIndex (rh : RiemannHypothesis) (c ε : ℝ) (cp : 0<c) (ep : 0<ε) :
    ∃u₀ : ℝ,∀ᶠ N : ℕ in atTop,∀ (u : ℝ) (e : ℕ),u₀≤u → u≤c*rootScale N → 64≤e →
    let y : ℕ := 2^e
    let Y := log (y:ℝ)
    let X := exp (u*Y)
    u≤Y → Y≤u^4 → exp (-((c/3+ε)*H N))≤SmoothRatios.Ψ y X/X := by
  obtain ⟨U,major⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  refine ⟨max 1 U,?_⟩
  filter_upwards [geometry,overhead (530+log c) (ε/c) (div_pos ep cp),
    lamTop.eventually_ge_atTop (2*log (8*c))] with N geo overheadBound lamBig
  intro u e u0 uc e64 y Y X uy yu
  have up := zero_lt_one.trans_le ((le_max_left _ _).trans u0)
  have xp : 0<rootScale N := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have lp := zero_lt_one.trans_le geo.2.1
  have uLog := log_le_log up uc
  rw [log_mul cp.ne' xp.ne'] at uLog
  have lLog : TiltedPrimeBand.L u≤lam N := by
    unfold TiltedPrimeBand.L
    rw [log_mul (by norm_num : (8:ℝ)≠0) up.ne']
    rw [log_mul (by norm_num : (8:ℝ)≠0) cp.ne'] at lamBig
    linarith only [uLog,indexLog N geo.1 geo.2.1,lamBig,lp]
  have lpos : 0<TiltedPrimeBand.L u := log_pos (by have h := (le_max_left _ _).trans u0;change 1<8*u;linarith)
  have logL := log_le_log lpos lLog
  have A := major u ((le_max_right _ _).trans u0) e e64 uy yu
  change |log (SmoothRatios.Ψ y X/X)+u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at A
  have price : log u+(530+log (TiltedPrimeBand.L u))≤(1/3+ε/c)*lam N := by
    linarith only [uLog,indexLog N geo.1 geo.2.1,logL,overheadBound,show (1/3+ε/c)*lam N=lam N/3+(ε/c)*lam N by ring]
  have epay := mul_le_mul_of_nonneg_left price up.le
  have cap := mul_le_mul_of_nonneg_right uc (mul_nonneg (add_nonneg (by norm_num : (0:ℝ)≤1/3) (div_nonneg ep.le cp.le)) lp.le)
  have eq : c*rootScale N*((1/3+ε/c)*lam N)=(c/3+ε)*H N := by
    change c*rootScale N*((1/3+ε/c)*lam N)=(c/3+ε)*(rootScale N*lam N)
    field_simp [cp.ne'] <;> ring
  rw [eq] at cap
  have Xp := exp_pos (u*Y)
  have pref : 0<SmoothRatios.Ψ y X/X := div_pos (SmoothRatios.positive (one_le_exp (mul_nonneg up.le (up.trans_le uy).le))) Xp
  apply (log_le_log_iff (exp_pos _) pref).mp
  rw [log_exp]
  linarith only [(abs_le.mp A).1,epay,cap,show u*(log u+(530+log (TiltedPrimeBand.L u)))=
    u*log u+u*(530+log (TiltedPrimeBand.L u)) by ring]

end FifthSharpDensity
#print axioms FifthSharpDensity.fromIndex
