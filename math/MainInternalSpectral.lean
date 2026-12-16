module

public import MainInternalPointReference
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Actual untrimmed progression margin throughout the internal main field. -/
noncomputable section
namespace MainInternalSpectral
open Filter Real IntegerInputScales FifthWindowCase FifthIncomingNormalization MainInternalRational MainInternalPhysicalScale
open MainInternalPhysicalEndpoint FifthIncoming
open FifthOwnRationalPopulation (rootScale workScale scaleTop workTop timeTop rootIdentity)
open scoped Classical Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

theorem sourceWidth : ∀ᶠ N : ℕ in atTop,(69/100:ℝ)*workScale N≤2*log (parentV N:ℝ) := by
  filter_upwards [bounds,scaleTop.eventually_ge_atTop 100000,workTop.eventually_ge_atTop 100000,
    geometry,eventually_gt_atTop (0:ℕ)] with N data big wbig geo np
  let x := rootScale N
  let W := workScale N
  let e : ℝ := topBits N
  let k : ℝ := kTop N
  have xp : 0<x := by linarith only [big]
  have lv := log_pos (by norm_num : (1:ℝ)<2)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have kU : k≤(720/1000:ℝ)*x := by
    have r : 415*kTop N≤359*mainDegree N+415 := by unfold kTop;omega
    have t : (415:ℝ)*k≤359*(mainDegree N:ℝ)+415 := by dsimp only [k];exact_mod_cast r
    linarith only [t,data.degreeHigh,big]
  have f : (N.size:ℝ)≤2*k*(e+2)+5 := by dsimp only [k,e];exact_mod_cast (topRounding N).2.2
  have pay := mul_le_mul_of_nonneg_right f lv.le
  have sz := (InputDegreeScale.disparity N np).1
  have nid : x*W=log (N:ℝ) := rootIdentity geo.1 geo.2.1
  have f' := mul_le_mul_of_nonneg_right kU (show 0≤2*(e*log 2) by exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) lv.le))
  have kg := mul_le_mul_of_nonneg_left l1 (show 0≤k by exact Nat.cast_nonneg _)
  have xw := mul_le_mul_of_nonneg_left wbig xp.le
  have E : (69/100:ℝ)*W≤e*log 2 := by
    apply (mul_le_mul_iff_right₀ xp).mp
    nlinarith only [pay,f',sz,nid,kg,kU,xw,big,l1]
  have width : topBits N≤2*boxBits (topBits N) (baseBits N) := by unfold boxBits;omega
  have width' : e≤2*(boxBits (topBits N) (baseBits N):ℝ) := by dsimp only [e];exact_mod_cast width
  have lower := mul_le_mul_of_nonneg_right width' lv.le
  simp only [parentV,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact E.trans (lower.trans_eq (by ring))

theorem margin :
    ∀ᶠ N : ℕ in atTop,∀(e q h b P : ℕ) (θ t K : ℝ),baseBits N≤e → e≤firstBits N →
    0<θ → next N e θ≤e → 0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<P → P≤2^e → 0<K → K≤8*(internalWidth N e:ℝ)^2/q →
    (workScale N+rootScale N*logCut N e θ)/10 ≤
    15*log (ShortScorePhysicalWidth.outer N q h b t)-33*log ((h:ℝ)*K)-15*log (P:ℝ) := by
  filter_upwards [bounds,sourceWidth,terminalLog,scaleTop.eventually_ge_atTop 100000,
    timeTop.eventually_ge_atTop 100000,baseTop.eventually_ge_atTop 32,eventually_gt_atTop (0:ℕ)]
    with N data src bot ax Hg size np
  intro e q h b P θ t K elo ehi _θp nextLe qp _qhi hp hh bL bU t0 t1 Pp Phi Kp Kcap
  let x := rootScale N
  let d : ℝ := mainDegree N
  let W := workScale N
  let Y := logCut N e θ
  let V := internalWidth N e
  let X := ShortScorePhysicalWidth.outer N q h b t
  have xp : 0<x := by linarith only [ax]
  have wp : 0<W := mul_pos xp (by linarith only [Hg] : 0<H N)
  have vlow := (widthRange elo ehi).1
  have v32 : 32≤V := size.trans vlow
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have v1 : 1≤(V:ℝ) := Nat.one_le_cast.mpr ((by decide : 1≤32).trans v32)
  have vLog := log_nonneg v1
  have bp : 0<b := Nat.cast_pos.mp ((half_pos vp).trans_le bL)
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hh;omega))
  have dp : 0<mainDegree N := (by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1
  have d1 : 1≤d := Nat.one_le_cast.mpr dp
  have rl := log_nonneg (FifthHighEndpoint.rowLower dp t)
  have ns := log_nonneg (Nat.one_le_cast.mpr (Nat.size_pos.mpr np))
  have ql := log_nonneg (Nat.one_le_cast.mpr qp)
  have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
  have l1 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l8 : log 8≤7 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have htop := log_le_log h0 (Nat.cast_le.mpr hh)
  rw [Nat.cast_mul,log_mul mp.ne' vp.ne'] at htop
  have bbot := log_le_log (half_pos vp) bL
  rw [log_div vp.ne' (by norm_num)] at bbot
  have bpow := mul_le_mul_of_nonneg_left bbot (sub_nonneg.mpr d1)
  obtain ⟨_,eq⟩ := FifthHighEndpoint.outerLog (N:=N) np qp hp bp (t:=t)
  rw [Nat.cast_sub dp,Nat.cast_one] at eq
  have spec := log_le_log Kp Kcap
  rw [log_div (mul_pos (by norm_num) (sq_pos_of_pos vp)).ne' q0.ne',
    log_mul (by norm_num) (sq_pos_of_pos vp).ne',log_pow,Nat.cast_ofNat] at spec
  have Ylow := bot.trans (log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<2) : 0<2^baseBits N)) (Nat.cast_le.mpr vlow))
  have eb : e≤2*boxBits e (baseBits N) := by unfold boxBits;omega
  have er : (e:ℝ)≤2*(boxBits e (baseBits N):ℝ) := by exact_mod_cast eb
  have vse : (e:ℝ)*log 2≤2*log (V:ℝ) := by
    simp only [V,internalWidth,FifthHighBoxes.width,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact (mul_le_mul_of_nonneg_right er l2).trans_eq (by ring)
  have pl := (log_le_log (Nat.cast_pos.mpr Pp : 0<(P:ℝ)) (Nat.cast_le.mpr Phi))
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at pl
  have ey : Y≤2*log (V:ℝ) := by
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr nextLe : (next N e θ:ℝ)≤(e:ℝ)) l2
    change log (((2^next N e θ:ℕ):ℝ))≤_
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact a.trans vse
  have geo : 30*log (parentV N:ℝ)-18*log (M N:ℝ)+(15*d-129)*log (V:ℝ)-15*d*log 2-33*log 8≤
      15*log X-33*log ((h:ℝ)*K)-15*log (P:ℝ) := by
    rw [log_mul h0.ne' Kp.ne']
    change log X=log 8+21*log (N.size:ℝ)+2*log (parentV N:ℝ)+log (h:ℝ)+(d-1)*log (b:ℝ)+
      log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) at eq
    linarith only [eq,bpow,spec,htop,rl,ns,ql,pl.trans vse,l2,log_nonneg (by norm_num : (1:ℝ)≤8)]
  have dc : (124/10:ℝ)*x≤15*d-129 := by linarith only [data.degreeLow,ax]
  have reserve := mul_le_mul_of_nonneg_right dc vLog
  have keep := mul_le_mul_of_nonneg_left ey xp.le
  have pay := mul_le_mul_of_nonneg_left Ylow xp.le
  have dlog := mul_le_mul_of_nonneg_left l1 (zero_le_one.trans d1)
  have budget := mul_le_mul_of_nonneg_left Hg xp.le
  change x*100000≤W at budget
  change x*((24/25:ℝ)*H N)≤x*log (V:ℝ) at pay
  have paid : (24/25:ℝ)*W≤x*log (V:ℝ) := by
    change (24/25:ℝ)*(x*H N)≤_
    linarith only [pay]
  change (W+x*Y)/10≤_
  apply le_trans _ geo
  change (69/100:ℝ)*W≤_ at src
  have height := data.height
  change log (M N:ℝ)≤(121/100:ℝ)*W at height
  linarith only [src,height,reserve,keep,paid,dlog,budget,l8,data.degreeHigh,ax]

end MainInternalSpectral
#print axioms MainInternalSpectral.margin
