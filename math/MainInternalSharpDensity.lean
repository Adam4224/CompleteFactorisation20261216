module

public import MainInternalRationalLaw

@[expose] public section

/-! Astra 6.2. A sharp density floor for the main-field saddle interval. -/
noncomputable section
namespace MainInternalSharpDensity
open Real Filter IntegerInputScales FifthOwnRationalPopulation
open scoped Topology
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

theorem density (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(e X : ℕ) (u : ℝ),64≤e → 0<X → rootScale N≤10*u → u≤(289/100:ℝ)*rootScale N →
    (24/25:ℝ)*H N≤log ((2^e:ℕ):ℝ) → log ((2^e:ℕ):ℝ)≤workScale N →
    (X:ℝ)=exp (u*log ((2^e:ℕ):ℝ)) →
    exp (-(965/1000:ℝ)*H N)≤SmoothRatios.Ψ (2^e) X/X := by
  obtain ⟨s,law⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  filter_upwards [geometry,scaleTop.eventually_ge_atTop (max 100000 (10*s)),lamTop.eventually_ge_atTop 4000000,
    IntegerInputScales.powers 1,lamTop.eventually (TiltedLimits.logBudget 4000 (by norm_num : (0:ℝ)<1)),
    eventually_gt_atTop (1:ℕ)] with N g big ll lp ln n1
  intro e X u bits x0 ulo uhi Yl Yh id
  let a := rootScale N
  let Y := log ((2^e:ℕ):ℝ)
  have al : (100000:ℝ)≤a := (le_max_left _ _).trans big
  have ap : 0<a := by linarith only [al]
  have up : 0<u := by linarith only [ulo,al]
  have gu : s≤u := by linarith only [ulo,(le_max_right _ _).trans big]
  have d0 : 0<D N := zero_lt_one.trans_le g.1
  have llo : u≤Y := by
    have h := mul_le_mul_of_nonneg_left ll ap.le
    change a*4000000≤H N at h
    linarith only [uhi,h,Yl,ap]
  have lhi : Y≤u^4 := by
    rw [pow_one] at lp
    change L N≤a at lp
    have lu : lam N≤2*a := g.2.2.1.trans (by linarith only [lp])
    have z := mul_le_mul_of_nonneg_left lu ap.le
    have v := mul_le_mul_of_nonneg_left z ap.le
    change workScale N≤a*(a*(2*a)) at v
    have p := pow_le_pow_left₀ ap.le ulo 4
    have bigA := mul_le_mul_of_nonneg_right al (pow_nonneg ap.le 3)
    nlinarith only [Yh,v,p,bigA,pow_nonneg ap.le 3]
  have z := law u gu e bits llo lhi
  rw [←id] at z
  have n0 : 0≤log (N:ℝ) := log_nonneg (Nat.one_le_cast.mpr n1.le)
  have dl : D N≤log (N:ℝ) := div_le_self n0 g.2.1
  have dl' := log_le_log d0 dl
  change log (D N)≤lam N at dl'
  have la : log a≤lam N/3 := by
    change log ((D N)^(1/3:ℝ))≤_
    rw [log_rpow d0]
    linarith only [dl']
  have lu := log_le_log up uhi
  rw [log_mul (by norm_num) ap.ne'] at lu
  have logu : log u≤lam N/3+2 := by
    linarith only [lu,la,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<289/100)]
  have log8u : TiltedPrimeBand.L u≤lam N := by
    change log (8*u)≤_
    rw [log_mul (by norm_num) up.ne']
    linarith only [logu,ll,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have lgpos : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [ulo,al])
  have llog := log_le_log lgpos log8u
  rw [rpow_one] at ln
  have combined : log u+(530+log (TiltedPrimeBand.L u))≤(1/3+1/2000:ℝ)*lam N := by
    linarith only [logu,llog,ln,ll]
  have cost := mul_le_mul_of_nonneg_left combined up.le
  have upper := mul_le_mul_of_nonneg_right uhi (show 0≤(1/3+1/2000:ℝ)*lam N by
    exact mul_nonneg (by norm_num) (zero_le_one.trans g.2.1))
  have Q : 0<(X:ℝ) := Nat.cast_pos.mpr x0
  have good := SmoothRatios.positive (by exact_mod_cast x0 : (1:ℝ)≤X) (y:=2^e)
  apply (le_log_iff_exp_le (div_pos good Q)).mp
  have er := (abs_le.mp z).1
  change -(u*(530+log (TiltedPrimeBand.L u)))≤log (SmoothRatios.Ψ (2^e) X/X)+u*log u at er
  change -(965/1000:ℝ)*(a*lam N)≤_
  nlinarith only [cost,upper,er,mul_pos ap (zero_lt_one.trans_le g.2.1)]

end MainInternalSharpDensity
#print axioms MainInternalSharpDensity.density
