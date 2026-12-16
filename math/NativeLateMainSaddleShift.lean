module

public import OriginalScalarShiftTypical

@[expose] public section

/-! Astra 6.2. Power-saving comparison across a full actual high denominator
range, paying its saddle drift at the work scale. -/
noncomputable section
namespace NativeLateMainSaddleShift

open Filter Real IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale scaleTop workScale)
open FixedContentBand OriginalScalarScoreTypical
open scoped Classical Topology
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem shifted (rh : RiemannHypothesis) (K₁ : ℝ) (K₀ : 0≤K₁) :
    ∀ᶠ N : ℕ in atTop,∀e X x p : ℕ,0<x → x≤X → 0<p →
    let u := index e X p
    let Y := levelY e
    let J := log ((X:ℝ)/x)
    rootScale N≤20*u → u≤20*rootScale N → H N≤20*Y → Y≤20*workScale N →
    workScale N≤200*Y → J≤K₁*rootScale N → 0<dens e x p → 0<dens e X p →
    |dens e x p-dens e X p|≤delta N*dens e X p := by
  obtain ⟨u₀,shift⟩ := eventually_atTop.mp (PhysicalSmoothShift.logRatio rh)
  let K := TiltedCentralScale.errorConst+42
  have K0 : 0≤K := by
    dsimp only [K,TiltedCentralScale.errorConst,TiltedCentralScale.k4]
    nlinarith only [TiltedMoments.constantNonneg 3,sq_nonneg TiltedCentralScale.k3]
  let C := 8*K+96
  filter_upwards [saddleScale 20 (max u₀ 192) (by norm_num),geometry,FifthOwnRationalPopulation.timeTop.eventually_ge_atTop (400*K₁),
    absorbed (51200*K₁) (by positivity) 0,absorbed (80*C) (by positivity) 12,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp Dtop).eventually_ge_atTop 80] with N
    saddles geo large debit price size
  intro e X x p xp xX pp u Y J ulo uhi Ylo Yhi long Jcap d0 D0
  have dp := zero_lt_one.trans_le geo.1
  let a := rootScale N
  change a≤20*u at ulo
  change u≤20*a at uhi
  have ap : 0<a := rpow_pos_of_pos dp _
  have H0 : 0<H N := mul_pos ap (zero_lt_one.trans_le geo.2.1)
  have Yp : 0<Y := pos_of_mul_pos_right (H0.trans_le Ylo) (by norm_num)
  have ⟨bits,ui,uY,Yu,_,β1,γY⟩ := saddles e u ulo uhi Ylo Yhi
  have ub : 192≤u := (le_max_right _ _).trans ui
  have up : 0<u := (by norm_num : (0:ℝ)<192).trans_le ub
  have ux : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have uX : 0<(X:ℝ) := Nat.cast_pos.mpr (xp.trans_le xX)
  have pp' : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have J0 : 0≤J := log_nonneg ((one_le_div ux).mpr (Nat.cast_le.mpr xX))
  let γ := 1-SmoothRatios.saddle e (u*Y)
  have γ0 : 0≤γ := sub_nonneg.mpr β1
  have Le : 4≤TiltedPrimeBand.L u := by
    have a : log 256≤log (8*u) := log_le_log (by norm_num) (by linarith only [ub])
    have low := Real.log_two_gt_d9
    rw [show (256:ℝ)=2^8 by norm_num,log_pow] at a
    norm_num only [Nat.cast_ofNat] at a
    change 4≤log (8*u)
    exact (show (4:ℝ)≤8*0.6931471803 by norm_num).trans ((mul_le_mul_of_nonneg_left low.le (by norm_num)).trans a)
  have Lhi : TiltedPrimeBand.L u≤L N := by
    have f : 80≤(D N)^(2/3:ℝ) := by
      exact size
    have y := mul_le_mul_of_nonneg_right f ap.le
    change 80*a≤(D N)^(2/3:ℝ)*(D N)^(1/3:ℝ) at y
    rw [←rpow_add dp,show (2/3:ℝ)+1/3=1 by norm_num,rpow_one] at y
    apply log_le_log (mul_pos (by norm_num) up)
    linarith only [y,uhi]
  have fit : |J|≤Y*(TiltedPrimeBand.L u)^5/2 := by
    rw [abs_of_nonneg J0]
    have z := one_le_pow₀ (n := 5) (show 1≤TiltedPrimeBand.L u by linarith only [Le])
    have zz := mul_le_mul_of_nonneg_left z Yp.le
    have h := mul_le_mul_of_nonneg_left large ap.le
    change a*(400*K₁)≤workScale N at h
    nlinarith only [zz,long,h,Jcap]
  have gamma : γ*a≤12800/a := by
    have cap := γY.trans (mul_le_mul_of_nonneg_left (Lhi.trans geo.2.2.2.1) (by norm_num : (0:ℝ)≤32))
    change γ*Y≤32*(2*lam N) at cap
    have t := mul_le_mul_of_nonneg_left long γ0
    change γ*(a*(a*lam N))≤γ*(200*Y) at t
    have p : γ*a*a*lam N≤12800*lam N := by nlinarith only [cap,t]
    exact (le_div_iff₀ ap).mpr ((mul_le_mul_iff_left₀ (zero_lt_one.trans_le geo.2.1)).mp p)
  let δ := delta N
  have δ0 : 0<δ := div_pos (rpow_pos_of_pos dp _) (by norm_num)
  have δ1 : δ≤1 := (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr
    ((rpow_le_one_of_one_le_of_nonpos geo.1 (by norm_num : -(1/4:ℝ)≤0)).trans (by norm_num))
  have pay₁ : γ*|J|≤δ/4 := by
    rw [abs_of_nonneg J0]
    have g := mul_le_mul_of_nonneg_left Jcap γ0
    have b := mul_le_mul_of_nonneg_right gamma K₀
    have l : γ*J≤12800*K₁/a := by
      calc
        _ ≤ γ*(K₁*a) := g
        _ = (γ*a)*K₁ := by ring
        _ ≤ (12800/a)*K₁ := b
        _ = _ := by ring
    have h := debit
    rw [pow_zero,mul_one] at h
    exact l.trans (by linarith only [h,show (51200:ℝ)*K₁/a=4*(12800*K₁/a) by ring])
  have pay₂ : 8*TiltedPrefix.tolerance u≤δ/4 := by
    have pow := pow_le_pow_left₀ (show 0≤TiltedPrimeBand.L u by linarith only [Le]) Lhi 12
    have L1 : 1≤L N := (by norm_num : (1:ℝ)≤4).trans (Le.trans Lhi)
    have one : 1≤(L N)^12 := one_le_pow₀ (n := _) L1
    have raw : 8*TiltedPrefix.tolerance u≤C*(L N)^12/u := by
      change 8*(K*(TiltedPrimeBand.L u)^12/u+9/u+3/u)≤_
      rw [←add_div,←add_div,←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ up.le
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_left pow K0,one]
    apply raw.trans
    apply (div_le_iff₀ up).mpr
    have f := (div_le_iff₀ ap).mp price
    have d := (mul_le_mul_of_nonneg_left ulo δ0.le).trans_eq (show δ*(20*u)=20*(δ*u) by ring)
    change 80*C*(L N)^12≤δ*a at f
    calc
      _ ≤ δ*a/80 := (le_div_iff₀ (by norm_num : (0:ℝ)<80)).mpr (by
        rw [show C*(L N)^12*80=80*C*(L N)^12 by ring]
        exact f)
      _ ≤ 20*(δ*u)/80 := div_le_div_of_nonneg_right d (by norm_num)
      _ = _ := by ring

  have expY : u*Y=log ((X:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
  have expLower : exp (u*Y-J)=(x:ℝ)/p := by
    rw [expY,exp_sub,exp_log (div_pos uX pp')]
    dsimp only [J]
    rw [exp_log (div_pos uX ux)]
    field_simp [uX.ne',ux.ne',pp'.ne'] <;> ring
  let q := dens e x p/dens e X p
  have qp : 0<q := div_pos d0 D0
  have logd := shift u ((le_max_left _ _).trans ui) e J bits uY Yu fit
  change |log (PhysicalSmoothProjection.density (2^e) (exp (u*Y-J))/
    PhysicalSmoothProjection.density (2^e) (exp (u*Y)))-γ*J|≤_ at logd
  rw [expLower,expY,exp_log (div_pos uX pp')] at logd
  change |log q-γ*J|≤_ at logd
  have logq : |log q|≤δ/2 := by
    have tri := abs_sub_le (log q) (γ*J) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_nonneg γ0] at tri
    exact tri.trans ((add_le_add (logd.trans pay₂) pay₁).trans_eq (by ring))
  have near := abs_exp_sub_one_le (logq.trans (by linarith only [δ1] : δ/2≤1))
  rw [exp_log qp] at near
  have final : |q-1|≤δ := near.trans (by linarith only [logq])
  rw [show q-1=(dens e x p-dens e X p)/dens e X p by dsimp only [q];field_simp [D0.ne'],
    abs_div,abs_of_pos D0] at final
  exact (div_le_iff₀ D0).mp final

end NativeLateMainSaddleShift
