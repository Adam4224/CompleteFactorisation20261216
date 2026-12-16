module

public import PrintedPhaseOrder

@[expose] public section

/-! Astra 6.2. Starting from the actual integer input, derive the
common scale and sieve inequalities used by every field and level. -/
noncomputable section
namespace IntegerInputScales
open Filter Real
open scoped Topology

def lam (N : ℕ) := log (log (N:ℝ))
def D (N : ℕ) := log (N:ℝ)/lam N
def L (N : ℕ) := log (2*D N)
def H (N : ℕ) := (D N)^(1/3:ℝ)*lam N
def B (N : ℕ) := (10+(N.size.size:ℝ))^3

theorem logSize {n : ℕ} (hn : 0<n) : (n.size:ℝ)≤2*log (n:ℝ)+1 := by
  have lb : (1/2:ℝ)≤log 2 := (show (1/2:ℝ)<0.6931471803 by norm_num).le.trans Real.log_two_gt_d9.le
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr hn).ne'
  have h : (2:ℝ)^k≤(n:ℝ) := by exact_mod_cast (Nat.lt_size.mp (by omega : k<n.size))
  have q := log_le_log (by positivity) h
  rw [log_pow] at q
  have t := mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg k)
  rw [hk,Nat.cast_succ]
  linarith only [q,t]

theorem lamTop : Tendsto lam atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem geometry : ∀ᶠ N : ℕ in atTop,1≤D N ∧ 1≤lam N ∧ lam N≤2*L N ∧ L N≤2*lam N ∧ lam N≤D N := by
  filter_upwards [lamTop.eventually_ge_atTop 8,eventually_ge_atTop (4:ℕ)] with N ln n4
  have nz : (1:ℝ)<N := by exact_mod_cast (by omega : 1<N)
  have np := log_pos nz
  have lp : 0<lam N := by linarith only [ln]
  have lamExp : exp (lam N)=log (N:ℝ) := exp_log np
  have Dp : 0<D N := div_pos np lp
  have lgD : log (D N)=lam N-log (lam N) := log_div np.ne' lp.ne'
  have half := log_le_sub_one_of_pos (half_pos lp)
  rw [log_div lp.ne' (by norm_num)] at half
  have ltwo := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have q0 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have le := log_nonneg (by linarith only [ln] : 1≤lam N)
  have geom : L N=log 2+log (D N) := log_mul (by norm_num) Dp.ne'
  have series := Real.pow_div_factorial_le_exp (lam N) lp.le 3
  norm_num [Nat.factorial] at series
  have LL : lam N≤D N := by
    change _≤log (N:ℝ)/lam N;apply (le_div_iff₀ lp).mpr;rw [←lamExp]
    nlinarith only [series,mul_le_mul_of_nonneg_right ln (sq_nonneg (lam N))]
  exact ⟨by linarith only [ln,LL],by linarith only [ln],by linarith only [lgD,geom,half,ltwo,q0],
    by linarith only [lgD,geom,ltwo,le,ln],LL⟩

theorem Dtop : Tendsto D atTop atTop := tendsto_atTop.mpr (fun b =>
  (lamTop.eventually_ge_atTop b).and geometry |>.mono (fun _ h => h.1.trans h.2.2.2.2.2))

theorem Ltop : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (Dtop.const_mul_atTop (by norm_num : (0:ℝ)<2))

theorem bits : ∀ᶠ N : ℕ in atTop, B N≤512*(L N)^3 := by
  filter_upwards [geometry,lamTop.eventually_ge_atTop 16,eventually_ge_atTop (4:ℕ)] with N geo l16 n4
  have np : 0<N := by omega
  have logn : 1≤log (N:ℝ) := by
    have np' : 1<(N:ℝ) := by exact_mod_cast (by omega : 1<N)
    have l := log_le_sub_one_of_pos (log_pos np')
    change 16≤log (log (N:ℝ)) at l16
    linarith only [l,l16]
  have sr := (logSize np)
  have sn : 0<N.size := Nat.size_pos.mpr np
  have b := log_le_log (Nat.cast_pos.mpr sn) (by linarith only [sr,logn] : (N.size:ℝ)≤3*log (N:ℝ))
  rw [log_mul (by norm_num) (zero_lt_one.trans_le logn).ne'] at b
  have cut := logSize sn
  have budget : 10+(N.size.size:ℝ)≤8*L N := by
    change log (N.size:ℝ)≤log 3+lam N at b
    linarith only [cut,b,geo.2.2.1,l16,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  exact (pow_le_pow_left₀ (by positivity) budget 3).trans_eq (by ring)

theorem powers (k : ℕ) : ∀ᶠ N : ℕ in atTop,(L N)^k≤(D N)^(1/3:ℝ) := by
  have pr := Dtop.eventually (TiltedLimits.polylog 1 k (by norm_num : (0:ℝ)<1/3))
  filter_upwards [pr,geometry,Ltop.eventually_ge_atTop 1] with N price geo L1
  rw [one_mul] at price
  apply le_trans _ price
  apply pow_le_pow_left₀ (zero_le_one.trans L1)
  exact log_le_log (mul_pos (by norm_num) (zero_lt_one.trans_le geo.1))
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)≤8) (zero_le_one.trans geo.1))

theorem schedule (ρ : ℝ) : ∀ᶠ N : ℕ in atTop,
    8000000≤D N ∧ 16≤L N ∧ 1≤lam N ∧ lam N≤2*L N ∧ 1≤B N ∧ (B N)^4≤(L N)^13 ∧
    (L N)^16≤H N ∧ 8*B N*log (D N)≤(L N)^5/4 ∧
    2*ρ+20≤L N ∧ SmoothEuler.tiltConstant 1≤L N/4 := by
  filter_upwards [geometry,bits,powers 16,Dtop.eventually_ge_atTop 8000000,
    Ltop.eventually_ge_atTop ((512:ℝ)^4),Ltop.eventually_ge_atTop (2*ρ+20),
    Ltop.eventually_ge_atTop (4*SmoothEuler.tiltConstant 1)] with N g bound pw size high r ti
  have L16 : 16≤L N := (by norm_num : (16:ℝ)≤512^4).trans high
  have Lz : 0≤L N := by linarith only [L16]
  have bp : 1≤B N := one_le_pow₀ (n := 3) (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)] : (1:ℝ)≤10+N.size.size)
  have b4 := pow_le_pow_left₀ (zero_le_one.trans bp) bound 4
  have l13 := mul_le_mul_of_nonneg_right high (pow_nonneg Lz 12)
  have b13 : (B N)^4≤(L N)^13 := by nlinarith only [b4,l13]
  have hd := mul_le_mul_of_nonneg_left g.2.1 (rpow_nonneg (zero_le_one.trans g.1) (1/3:ℝ))
  rw [mul_one] at hd
  have lnD : log (D N)≤L N := by
    apply log_le_log (zero_lt_one.trans_le g.1)
    linarith only [g.1]
  have b5 := mul_le_mul bound lnD (log_nonneg g.1) (by positivity)
  have large : 16384≤L N := (by norm_num : (16384:ℝ)≤512^4).trans high
  have gain := mul_le_mul_of_nonneg_right large (pow_nonneg Lz 4)
  exact ⟨size,L16,g.2.1,g.2.2.1,bp,b13,pw.trans hd,by nlinarith only [b5,gain],r,by linarith only [ti]⟩
end IntegerInputScales
#print axioms IntegerInputScales.schedule
