module

public import PhysicalOuterComparison
public import MainRoutedSchedule

@[expose] public section

/-! Astra 6.2. At a terminal cutoff the drift across an entire physical
box is bounded. Across a shorter radial displacement it tends to zero. -/
noncomputable section
namespace PhysicalHighCutoffDrift
open Filter Real Finset IntegerInputScales OriginalUniformSignedScales FifthOwnRationalPopulation
open scoped Topology Classical BigOperators
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem shift (rh : RiemannHypothesis) (C ε : ℝ) (C0 : 0≤C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e : ℕ) (u J : ℝ),
      rootScale N≤10*u → u≤3*rootScale N → (24/25:ℝ)*H N≤levelY e → levelY e≤workScale N →
      workScale N≤10000*levelY e → |J|≤C*rootScale N →
      |log (PhysicalSmoothProjection.density (2^e) (exp (u*levelY e-J))/PhysicalSmoothProjection.density (2^e) (exp (u*levelY e)))|
        ≤ε := by
  obtain ⟨u₀,law⟩ := eventually_atTop.mp ((PhysicalSmoothShift.logRatio rh).and (FifthChildRadial.toleranceSmall (ε/2) (half_pos ep)))
  filter_upwards [saddleScale 20 u₀ (by norm_num),scaleTop.eventually_ge_atTop 1000,
    scaleTop.eventually_ge_atTop (2560000*C/ε),lamTop.eventually_ge_atTop (4*C+1),Dtop.eventually_ge_atTop 12,geometry] with N saddle big huge lm db geo
  intro e u J lo hi yl yh largeCut bound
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
  have pay := (mul_le_mul_of_nonneg_left largeCut pos).trans_eq (show γ*(10000*Y)=10000*(γ*Y) by ring)
  have tilt' := tilt.trans (mul_le_mul_of_nonneg_left logbound (by norm_num))
  have room : (γ*a^2)*l≤1280000*l:=by
    have E : workScale N=a^2*l:=by change a*(a*l)=a^2*l;ring
    have hb : γ*Y≤128*l := tilt'.trans_eq (by ring)
    calc (γ*a^2)*l=γ*workScale N := by rw [E];ring
         _≤10000*(γ*Y) := pay
         _≤10000*(128*l) := mul_le_mul_of_nonneg_left hb (by norm_num)
         _=1280000*l := by ring
  have tiltSmall : γ*a^2≤1280000:=(mul_le_mul_iff_left₀ lp).mp room
  have gain := mul_le_mul_of_nonneg_left bound pos
  have budget : γ*|J|≤ε/2:=by
    change |J|≤C*a at bound
    have p:=mul_le_mul_of_nonneg_right tiltSmall C0
    have p' := (div_le_iff₀ ep).mp huge
    change 2560000*C≤a*ε at p'
    apply (mul_le_mul_iff_left₀ ap).mp
    have gg:=mul_le_mul_of_nonneg_right gain ap.le
    change γ*|J| * a≤γ*(C*a)*a at gg
    calc (γ*|J|)*a≤γ*(C*a)*a := gg
         _=(γ*a^2)*C := by ring
         _≤1280000*C := p
         _≤(ε/2)*a := by linarith only [p']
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
  change |t|≤ε
  exact tr.trans ((add_le_add (raw.trans (law u u₁).2) budget).trans_eq (by ring))

theorem compare (rh : RiemannHypothesis) (C ε : ℝ) (C0 : 0≤C) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e X x p t : ℕ),0<p → p≤X → 0<t → t≤x →
      let u := FixedContentBand.index e X p
      let J := log (((X:ℝ)/p)/((x:ℝ)/t))
      rootScale N≤10*u → u≤3*rootScale N → (24/25:ℝ)*H N≤levelY e → levelY e≤workScale N →
      workScale N≤10000*levelY e → |J|≤C*rootScale N → FixedContentBand.dens e x t≤exp ε*FixedContentBand.dens e X p := by
  filter_upwards [shift rh C ε C0 ep,
    timeTop.eventually_gt_atTop 0] with N law Hp
  intro e X x p t pp pX tp tx u J lo hi yl yh largeCut gap
  have Yp := (mul_pos (by norm_num : (0:ℝ)<24/25) Hp).trans_le yl
  have a := law e u J lo hi yl yh largeCut gap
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
  exact (le_abs_self _).trans a

end PhysicalHighCutoffDrift
#print axioms PhysicalHighCutoffDrift.shift

#print axioms PhysicalHighCutoffDrift.compare
