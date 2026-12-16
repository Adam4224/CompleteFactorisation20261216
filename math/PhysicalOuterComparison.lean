module

public import AuxiliaryLocalCount
public import FifthChildRadial

@[expose] public section

/-! Astra 6.2. At a terminal cutoff the drift across an entire physical
box is bounded. Across a shorter radial displacement it tends to zero. -/
noncomputable section
namespace PhysicalOuterComparison
open Filter Real Finset IntegerInputScales OriginalUniformSignedScales FifthOwnRationalPopulation
open scoped Topology Classical BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem shift (rh : RiemannHypothesis) (C ε : ℝ) (C0 : 0≤C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e : ℕ) (u J : ℝ),
      rootScale N≤10*u → u≤3*rootScale N → (24/25:ℝ)*H N≤levelY e → levelY e≤workScale N →
      |J|≤C*rootScale N →
      |log (PhysicalSmoothProjection.density (2^e) (exp (u*levelY e-J))/PhysicalSmoothProjection.density (2^e) (exp (u*levelY e)))|
        ≤160*|J|/rootScale N+ε := by
  obtain ⟨u₀,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and (FifthChildRadial.toleranceSmall ε ep))
  filter_upwards [saddleScale 20 u₀ (by norm_num),scaleTop.eventually_ge_atTop 1000,
    lamTop.eventually_ge_atTop (4*C+1),Dtop.eventually_ge_atTop 12,geometry] with N saddle big lm db geo
  intro e u J lo hi yl yh bound
  let a := rootScale N
  let Y := levelY e
  let l := lam N
  let γ := 1-SmoothRatios.saddle e (u*Y)
  have ap : 0<a := (by norm_num : (0:ℝ)<1000).trans_le big
  have lp : 0<l := zero_lt_one.trans_le geo.2.1
  have up : 1≤u := by change 1000≤a at big;change a≤10*u at lo;linarith only [big,lo]
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) (mul_nonneg ap.le lp.le)).trans yl
  have W0 := Y0.trans yh
  have z := saddle e u (by change a≤20*u;linarith only [lo,up]) (by change u≤20*a;linarith only [hi,ap])
    (by change H N≤20*Y;change (24/25:ℝ)*H N≤Y at yl;linarith only [yl,Y0])
    (by change Y≤20*workScale N;linarith only [yh,W0])
  obtain ⟨bits,u₁,uY,Yu,_,β1,tilt⟩ := z
  have pos : 0≤γ := sub_nonneg.mpr β1
  have d1 : a≤D N := by
    change (D N)^(1/3:ℝ)≤D N
    nth_rw 2 [←rpow_one (D N)]
    exact rpow_le_rpow_of_exponent_le geo.1 (by norm_num)
  have pD := zero_lt_one.trans_le geo.1
  have logbound : TiltedPrimeBand.L u≤4*l := by
    have z := mul_le_mul_of_nonneg_right db pD.le
    have w : 8*u≤(2*D N)^2 := by nlinarith only [hi,d1,z]
    have a := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) (zero_lt_one.trans_le up)) w
    rw [log_pow] at a
    change log (8*u)≤2*L N at a
    change log (8*u)≤4*lam N
    linarith only [a,geo.2.2.2.1]
  have pay := (mul_le_mul_of_nonneg_left yl pos).trans (tilt.trans (mul_le_mul_of_nonneg_left logbound (by norm_num)))
  have cut : ((24/25:ℝ)*(γ*a))*l≤128*l := by
    change γ*((24/25:ℝ)*(a*l))≤32*(4*l) at pay
    nlinarith only [pay]
  have cleared : (24/25:ℝ)*(γ*a)≤128 := (mul_le_mul_iff_left₀ lp).mp cut
  have gcap : γ≤160/a := (le_div_iff₀ ap).mpr (by
    have c' : γ*a*(24/25)≤128 := by rw [mul_comm (γ*a)];exact cleared
    have h : γ*a≤128/(24/25:ℝ) := (le_div_iff₀ (by norm_num)).mpr c'
    exact h.trans (by norm_num))
  have L1 : 1≤TiltedPrimeBand.L u := by
    have z := log_le_log (by norm_num : (0:ℝ)<4) (show 4≤8*u by linarith only [up])
    have two := Real.log_two_gt_d9
    rw [show (4:ℝ)=2^2 by norm_num,log_pow] at z
    norm_num only [Nat.cast_ofNat] at z
    change 1≤log (8*u)
    exact (show (1:ℝ)≤2*(0.6931471803:ℝ) by norm_num).trans
      ((mul_le_mul_of_nonneg_left two.le (by norm_num : (0:ℝ)≤2)).trans z)
  have span : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    have z := mul_le_mul_of_nonneg_left lm ap.le
    change a*(4*C+1)≤a*l at z
    have yy := le_mul_of_one_le_right Y0 (one_le_pow₀ (n := 5) L1)
    change (24/25:ℝ)*(a*l)≤Y at yl
    change |J|≤C*a at bound
    nlinarith only [z,ap.le,yl,yy,bound,mul_nonneg C0 ap.le]
  have raw := (law u u₁).1 e J bits uY Yu span
  let t := log (PhysicalSmoothProjection.density (2^e) (exp (u*Y-J))/PhysicalSmoothProjection.density (2^e) (exp (u*Y)))
  change |t-γ*J|≤_ at raw
  have tr := abs_sub_le t (γ*J) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg pos] at tr
  have al := mul_le_mul_of_nonneg_right gcap (abs_nonneg J)
  change |t|≤_
  rw [show 160*|J|/a=(160/a)*|J| by ring]
  exact tr.trans ((add_le_add (raw.trans (law u u₁).2) al).trans (le_of_eq (add_comm _ _)))

/-- The two smooth densities may be at different parents in the same
octave. The signed shift includes the actual quotient of both parents. -/
theorem compare (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e X x p t : ℕ),0<p → p≤X → 0<t → t≤x →
      let u := FixedContentBand.index e X p
      let J := log (((X:ℝ)/p)/((x:ℝ)/t))
      rootScale N≤10*u → u≤3*rootScale N → (24/25:ℝ)*H N≤levelY e → levelY e≤workScale N →
      |J|≤C*rootScale N → FixedContentBand.dens e x t≤exp (160*C+1)*FixedContentBand.dens e X p := by
  filter_upwards [shift rh C 1 C0 zero_lt_one,scaleTop.eventually_gt_atTop 0,
    timeTop.eventually_gt_atTop 0] with N law ap Hp
  intro e X x p t pp pX tp tx u J lo hi yl yh gap
  have Yp := (mul_pos (by norm_num : (0:ℝ)<24/25) Hp).trans_le yl
  have a := law e u J lo hi yl yh gap
  have xp : 0<(x:ℝ) := Nat.cast_pos.mpr (tp.trans_le tx)
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr (pp.trans_le pX)
  have Xz := div_pos Xp (Nat.cast_pos.mpr pp)
  have xz := div_pos xp (Nat.cast_pos.mpr tp)
  have z : u*levelY e=log ((X:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
  have logdiff : log ((X:ℝ)/p)-J=log ((x:ℝ)/t) := by dsimp only [J];rw [log_div Xz.ne' xz.ne'];ring
  rw [z,logdiff,exp_log xz,exp_log Xz] at a
  have d0 : 0<FixedContentBand.dens e X p :=
    div_pos (SmoothRatios.positive (y:=2^e) ((one_le_div (Nat.cast_pos.mpr pp)).mpr (Nat.cast_le.mpr pX))) Xz
  have d1 : 0<FixedContentBand.dens e x t :=
    div_pos (SmoothRatios.positive (y:=2^e) ((one_le_div (Nat.cast_pos.mpr tp)).mpr (Nat.cast_le.mpr tx))) xz
  apply (div_le_iff₀ d0).mp ((log_le_iff_le_exp (div_pos d1 d0)).mp ?_)
  have frac' : 160*|J|/rootScale N≤160*C := (div_le_iff₀ ap).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left gap (by norm_num : (0:ℝ)≤160)])
  exact (le_abs_self _).trans (a.trans (add_le_add_left frac' 1))

end PhysicalOuterComparison
#print axioms PhysicalOuterComparison.shift
#print axioms PhysicalOuterComparison.compare
