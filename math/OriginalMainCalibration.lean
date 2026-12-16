module

public import MainInternalPhysicalEndpoint
public import OriginalUniformSignedScales

@[expose] public section

/-! Astra 6.2. The actual divided scalar anchors throughout the
original internal main levels, including the low recurrence. -/
noncomputable section
namespace OriginalMainCalibration

open Filter Real Finset IntegerInputScales FifthWindowCase
open MainInternalPhysicalEndpoint MainInternalRational FifthIncomingNormalization
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open scoped Topology BigOperators

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

theorem dividedAnchors (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b p : ℕ) (θ t l : ℝ),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<p → p≤2^e →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let z := ⌊l⌋₊
    X/(2*(((2^next N e θ:ℕ):ℝ)^C))≤l → l≤X →
    let u := FixedContentBand.index (next N e θ) z p
    0<z ∧ p≤z ∧ rootScale N≤10*u ∧ u≤(289/100:ℝ)*rootScale N ∧
    exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens (next N e θ) z p := by
  filter_upwards [outerRange,cutBounds,MainInternalSharpDensity.density rh,
    FifthNumericalDebit.bitsTop.eventually_ge_atTop 64,scaleTop.eventually_ge_atTop (1000*(C+10)),
    timeTop.eventually_ge_atTop 1000] with N outer cuts density bits aBig hBig
  intro e q h b p θ t l elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1 pp pY X z lo hi u
  let e' := next N e θ
  let Y := logCut N e θ
  let a := rootScale N
  let v : ℝ := (z:ℝ)/p
  let s : ℕ := ⌊v⌋₊
  obtain ⟨Xp,XL,XU⟩ := outer e q h b θ t elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1
  obtain ⟨YL,YU,form⟩ := cuts e θ θ0 nextLe ehi
  have Y1 : 1≤Y := by
    change (24/25:ℝ)*H N≤Y at YL
    linarith only [YL,hBig]
  have Yp := zero_lt_one.trans_le Y1
  have yp : 0<(((2^e':ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have lp : 0<l := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))).trans_le lo
  have lLog := log_le_log (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))) lo
  rw [log_div Xp.ne' (mul_pos (by norm_num) (rpow_pos_of_pos yp C)).ne',
    log_mul (by norm_num) (rpow_pos_of_pos yp C).ne',log_rpow yp] at lLog
  change log X-(log 2+C*Y)≤log l at lLog
  change (a/4)*Y≤log X at XL
  change log X≤(289/100:ℝ)*a*Y at XU
  change 1000*(C+10)≤a at aBig
  have k : 20*(C+10)≤a := by linarith only [C0,aBig]
  have kY := mul_le_mul_of_nonneg_right k Yp.le
  have log2 : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l2 : 2≤l := (log_le_log_iff (by norm_num) lp).mp (by
    nlinarith only [lLog,XL,kY,mul_le_mul_of_nonneg_left Y1 (by norm_num : (0:ℝ)≤10),C0,log2])
  have zHalf : l/2≤(z:ℝ) := by
    have b := Nat.lt_floor_add_one l
    change l<(z:ℝ)+1 at b
    linarith only [l2,b]
  have zr := (half_pos lp).trans_le zHalf
  have zlog := log_le_log (half_pos lp) zHalf
  rw [log_div lp.ne' (by norm_num)] at zlog
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have pLog : log (p:ℝ)≤7*Y := by
    have a := log_le_log pr (Nat.cast_le.mpr pY)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at a
    have l0 := log_nonneg (by norm_num : (1:ℝ)≤2)
    have first := mul_le_mul_of_nonneg_right θhi Yp.le
    change θ*Y≤(69/20:ℝ)*Y at first
    have b₁ : 0≤((5099/10000:ℝ)*baseBits N)*log 2 := mul_nonneg (by positivity) l0
    have b₂ : 0≤(FifthWindowCase.interior*(timeBits N:ℝ))*log 2 :=
      mul_nonneg (mul_nonneg (by norm_num [FifthWindowCase.interior]) (Nat.cast_nonneg _)) l0
    change ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)*log 2≤θ*Y at form
    nlinarith only [a,b₁,b₂,first,form,Yp.le]
  have vp : 0<v := div_pos zr pr
  have vLog : log v=log (z:ℝ)-log (p:ℝ) := log_div zr.ne' pr.ne'
  have v2 : 2≤v := (log_le_log_iff (by norm_num) vp).mp (by
    nlinarith only [zlog,lLog,XL,kY,pLog,vLog,Y1,log2,mul_nonneg C0 Yp.le])
  have sHalf : v/2≤(s:ℝ) := by
    have b := Nat.lt_floor_add_one v
    change v<(s:ℝ)+1 at b
    linarith only [b,v2]
  have sr := (half_pos vp).trans_le sHalf
  have slog := log_le_log (half_pos vp) sHalf
  rw [log_div vp.ne' (by norm_num)] at slog
  have low : (a/10)*Y≤log (s:ℝ) := by
    nlinarith only [slog,zlog,lLog,XL,kY,pLog,vLog,Y1,log2,mul_nonneg C0 Yp.le]
  have zs : (z:ℝ)≤X := (Nat.floor_le lp.le).trans hi
  have zx := log_le_log zr zs
  have vlogU : log v≤(289/100:ℝ)*a*Y := by
    linarith only [XU,zx,vLog,log_natCast_nonneg p]
  have les := log_le_log sr (Nat.floor_le vp.le)
  have high : log (s:ℝ)≤(289/100:ℝ)*a*Y := les.trans vlogU
  have su : 0<s := Nat.cast_pos.mp sr
  have zx' : 0<z := Nat.cast_pos.mp zr
  have bit : 64≤e' := bits.trans (le_max_left _ _)
  let u' := log (s:ℝ)/Y
  have id : u'*Y=log (s:ℝ) := div_mul_cancel₀ _ Yp.ne'
  have lower : a≤10*u' := le_of_mul_le_mul_right (by linarith only [id,low,mul_assoc (10:ℝ) u' Y]) Yp
  have upper : u'≤(289/100:ℝ)*a := le_of_mul_le_mul_right (by linarith only [id,high]) Yp
  have word : (s:ℝ)=exp (u'*log (((2^e':ℕ):ℝ))) := by
    change _=exp (u'*Y)
    rw [id,exp_log sr]
  have source := density e' s u' bit su lower upper YL YU word
  have floors : SmoothRatios.Ψ (2^e') s=SmoothRatios.Ψ (2^e') v := by simp [SmoothRatios.Ψ,s]
  rw [floors] at source
  have densityV : exp (-(965/1000:ℝ)*H N)/2≤SmoothRatios.Ψ (2^e') v/v := by
    have b := mul_le_mul_of_nonneg_left sHalf (exp_pos (-(965/1000:ℝ)*H N)).le
    exact (le_div_iff₀ vp).mpr (by linarith only [b,(le_div_iff₀ sr).mp source])
  have loss : exp (-(966/1000:ℝ)*H N)≤exp (-(965/1000:ℝ)*H N)/2 := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_sub,exp_le_exp]
    linarith only [log2,hBig]
  have ueq : u*Y=log v := div_mul_cancel₀ _ Yp.ne'
  have few : p≤z := Nat.cast_le.mp ((one_le_div pr).mp (v2.trans' (by norm_num : (1:ℝ)≤2)))
  refine ⟨zx',few,?_,?_,loss.trans densityV⟩
  · have between : u'≤u := le_of_mul_le_mul_right (by linarith only [id,ueq,les]) Yp
    exact lower.trans (mul_le_mul_of_nonneg_left between (by norm_num : (0:ℝ)≤10))
  · exact le_of_mul_le_mul_right (by linarith only [ueq,vlogU]) Yp

/-- Complete weighted octaves lose only a fixed logarithmic factor
relative to a lower bound on their individual divided densities. -/
theorem bandReference (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω α ε : ℝ) (C1 : 1≤C) (ω0 : 0<ω) (ε0 : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀(e x h P : ℕ) (w : ℕ→ℝ) (yP : 2^e≤P)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤w p ∧ w p≤1),
    0<h → h≤N → H N≤C*OriginalUniformSignedScales.levelY e →
    log ((2*P:ℕ):ℝ)≤C*ShortDescent.work N →
    (∀p∈CompleteBandMoment.allowed P h,exp (-(α*H N))≤FixedContentBand.dens e x p) →
    exp (-((α+ε)*H N))≤PhysicalPointTest.ref
      (.band P ω w yP ω0 wt : PhysicalPointTest.Request e) x h := by
  obtain ⟨P₀,count⟩ := eventually_atTop.mp (PhysicalParentBand.population rh grh)
  let F := 16*C/ω
  let gate : ℝ := (max 1 (log F+1))/ε
  filter_upwards [geometry,scaleTop.eventually_ge_atTop (max gate (C*max 8 (P₀:ℝ))),
    InputDegreeScale.logTop.eventually_ge_atTop 1] with N geo size logN
  intro e x h P w yP wt hp hn yL logP floor
  let J := CompleteBandMoment.allowed P h
  let Y := OriginalUniformSignedScales.levelY e
  let Q := log ((2*P:ℕ):ℝ)
  let W := ShortDescent.work N
  let T := exp (-(α*H N))
  have Pp : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP
  have Pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  have Qp : 0<Q := log_pos (Nat.one_lt_cast.mpr (by omega : 1<2*P))
  have C0 := zero_le_one.trans C1
  have ap := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) (1/3:ℝ)
  have Hp : 0<H N := mul_pos ap (zero_lt_one.trans_le geo.2.1)
  have Wp : 0<W := mul_pos ap Hp
  -- The prime lower bound and small log(h) are proved independently
  -- of the upper endpoint chosen for a complete octave.
  have lowH : rootScale N≤H N := le_mul_of_one_le_right ap.le geo.2.1
  have a1 : 1≤rootScale N := one_le_rpow geo.1 (by norm_num)
  have logPguard : P₀≤P ∧ log (h:ℝ)≤(P:ℝ)/8 := by
    have a := (le_max_right gate (C*max 8 (P₀:ℝ))).trans size
    have cp := zero_lt_one.trans_le C1
    have ep : exp Y≤(P:ℝ) := by
      change exp (log (((2^e:ℕ):ℝ)))≤_
      rw [exp_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0<(2:ℕ))))]
      exact Nat.cast_le.mpr yP
    have base := le_of_mul_le_mul_left (a.trans (lowH.trans yL)) cp
    have small : (P₀:ℝ)≤P := ((le_max_right 8 _).trans base).trans
      ((by linarith only [add_one_le_exp Y] : Y≤exp Y).trans ep)
    have t := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_max_left (8:ℝ) (P₀:ℝ)) C0).trans a)
      (zero_le_one.trans geo.2.1)
    change C*8*lam N≤H N at t
    have Ybig : 8*lam N≤Y := le_of_mul_le_mul_left (by nlinarith only [t,yL]) cp
    have paid : 8*log (N:ℝ)≤exp Y := by
      change 1≤log (N:ℝ) at logN
      apply (log_le_iff_le_exp (by linarith only [logN] : (0:ℝ)<8*log (N:ℝ))).mp
      rw [log_mul (by norm_num) (by linarith only [logN] : log (N:ℝ)≠0)]
      change log 8+lam N≤Y
      linarith only [Ybig,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    have valid := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn)
    refine ⟨by exact_mod_cast small,by linarith only [valid,paid,ep]⟩
  have cnt := count P logPguard.1 h hp logPguard.2
  rw [←CompleteBandMoment.allowedEq] at cnt
  change (P:ℝ)/(8*Q)≤(J.card:ℝ) at cnt
  have low (p : ℕ) (pj : p∈J) :
      ω*T/(2*(P:ℝ))≤w p*FixedContentBand.dens e x p/(p:ℝ) := by
    have b := (mem_filter.mp pj).1
    have pr : 0<(p:ℝ) := Nat.cast_pos.mpr (mem_filter.mp b).2.pos
    have ph := (mem_Ioc.mp (mem_filter.mp b).1).2
    have use := mul_le_mul (wt p b).1 (floor p pj) (exp_pos _).le (ω0.le.trans (wt p b).1)
    change ω*T≤_ at use
    exact (div_le_div_of_nonneg_left (mul_nonneg ω0.le (exp_pos _).le) pr (by exact_mod_cast ph)).trans
      (div_le_div_of_nonneg_right use pr.le)
  have all := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at all
  have paid := mul_le_mul_of_nonneg_right cnt
    (show 0≤ω*T/(2*(P:ℝ)) from div_nonneg (mul_nonneg ω0.le (exp_pos _).le)
      (mul_nonneg (by norm_num) Pr.le))
  have ratio : ω*T/(16*Q)≤PhysicalPointTest.ref
      (.band P ω w yP ω0 wt : PhysicalPointTest.Request e) x h := by
    change _≤∑ p∈J,w p*FixedContentBand.dens e x p/(p:ℝ)
    have eq : (P:ℝ)/(8*Q)*(ω*T/(2*(P:ℝ)))=ω*T/(16*Q) := by
      field_simp [Pr.ne',Qp.ne']
      ring
    rw [←eq]
    exact paid.trans all
  have id : rootScale N*W=log (N:ℝ) := ShortDescent.workIdentity N
    (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  have wL : log W≤lam N := log_le_log Wp (id ▸ le_mul_of_one_le_left Wp.le a1)
  have pay : 16*Q/ω≤exp (ε*H N) := by
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logP (by norm_num)) ω0.le)
    rw [show (16:ℝ)*(C*ShortDescent.work N)/ω=F*W by dsimp only [F,W];ring]
    have Fp : 0<F := div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le C1)) ω0
    apply (log_le_iff_le_exp (mul_pos Fp Wp)).mp
    rw [log_mul Fp.ne' Wp.ne']
    have sub := (le_max_left gate (C*max 8 (P₀:ℝ))).trans size
    have reserve := (div_le_iff₀ ε0).mp sub
    change max 1 (log F+1)≤rootScale N*ε at reserve
    have b := (le_max_right 1 (log F+1)).trans reserve
    have h := mul_le_mul_of_nonneg_right b (zero_le_one.trans geo.2.1)
    change _≤ε*(rootScale N*lam N)
    by_cases z : 0≤log F
    · have signs := mul_nonneg z (sub_nonneg.mpr geo.2.1)
      nlinarith only [h,signs,wL]
    · have z' : log F≤0 := le_of_not_ge z
      have e := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans reserve) (zero_le_one.trans geo.2.1)
      nlinarith only [e,z',wL]
  have exactPay : exp (-((α+ε)*H N))≤ω*T/(16*Q) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) Qp)).mpr
    have p := mul_le_mul_of_nonneg_right ((div_le_iff₀ ω0).mp pay) (exp_pos (-((α+ε)*H N))).le
    have eq : exp (ε*H N)*exp (-((α+ε)*H N))=T := by rw [←exp_add];congr 1;ring
    calc
      _=16*Q*exp (-((α+ε)*H N)) := by ring
      _≤_ := p
      _=ω*T := by rw [mul_comm (exp (ε*H N)) ω,mul_assoc,eq]
  exact exactPay.trans ratio

private theorem log2Power (e : ℕ) : Nat.log2 (2^e)=e := by
  rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]

theorem integerCaps (C F : ℝ) (C1 : 1≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e : ℕ) (u : ℝ),rootScale N≤C*u → u≤D N → 8≤u →
    (24/25:ℝ)*H N≤OriginalUniformSignedScales.levelY e →
    OriginalUniformSignedScales.levelY e≤workScale N →
    (∀j : ℕ,0<j → j≤N → (j.size:ℝ)≤u^4) ∧
    ((((2^e:ℕ).log2+2:ℕ):ℝ)≤u^4) ∧
    F*log (N:ℝ)≤u^4 ∧
    ∃z₀ : ℕ,0<z₀ ∧ z₀≤2^e ∧ u^10≤(z₀:ℝ) ∧ log z₀≤21*TiltedPrimeBand.L u := by
  let c := max 3 F
  have Cp := zero_lt_one.trans_le C1
  filter_upwards [geometry,ShortDescent.logarithmBudget (2*C^4*(c+2))
    (by positivity) 1 (by norm_num : (0:ℝ)<1/3),scaleTop.eventually_ge_atTop 1024,
    IntegerInputScales.schedule 0,InputDegreeScale.logTop.eventually_ge_atTop 1]
    with N geo money large sched logN
  intro e u low high u8 YL YU
  let a := rootScale N
  have dp := zero_lt_one.trans_le geo.1
  have lz : 0≤L N := by linarith only [sched.2.1]
  have a0 : 0≤a := rpow_nonneg dp.le _
  have a1 : 1≤a := one_le_rpow geo.1 (by norm_num)
  have up : 0<u := by linarith only [u8]
  have eN : a*workScale N=log (N:ℝ) :=
    ShortDescent.workIdentity N dp (zero_lt_one.trans_le geo.2.1)
  have wN : workScale N≤log (N:ℝ) := by
    rw [←eN]
    exact le_mul_of_one_le_left (mul_nonneg a0 (mul_nonneg a0 (zero_le_one.trans geo.2.1))) a1
  have nEq : log (N:ℝ)=a^3*lam N := by
    rw [←eN]
    change a*(a*(a*lam N))=_
    ring
  change 1≤log (N:ℝ) at logN
  rw [pow_one] at money
  change 2*C^4*(c+2)*L N≤a at money
  have budget : C^4*(c+2)*lam N≤a := by
    have paid := mul_le_mul_of_nonneg_left geo.2.2.1 (by positivity : 0≤C^4*(c+2))
    nlinarith only [paid,money]
  have top := mul_le_mul_of_nonneg_right budget (pow_nonneg a0 3)
  have fit := pow_le_pow_left₀ a0 low 4
  have move : (c+2)*log (N:ℝ)≤u^4 := by
    apply le_of_mul_le_mul_left _ (pow_pos Cp 4)
    rw [nEq]
    nlinarith only [top,fit]
  have charge : c*log (N:ℝ)+2≤u^4 := by linarith only [move,logN,mul_add (log (N:ℝ)) c 2]
  have three : 3*log (N:ℝ)+2≤u^4 := by
    have h := mul_le_mul_of_nonneg_right (le_max_left (3:ℝ) F) (zero_le_one.trans logN)
    linarith only [h,charge]
  let Y := OriginalUniformSignedScales.levelY e
  have b2 : (1/2:ℝ)≤log 2 :=
    (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have cut : (e:ℝ)+2≤u^4 := by
    have a := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg e)
    have ylog : Y=(e:ℝ)*log 2 := by
      dsimp only [Y,OriginalUniformSignedScales.levelY]
      rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    change Y≤workScale N at YU
    linarith only [a,ylog,YU,wN,three,logN]
  have raw := RoundedScoreCutoffs.ceilLog
    (mul_nonneg (by norm_num : (0:ℝ)≤10) (log_nonneg (by linarith only [u8] : 1≤u)))
  let z := RoundedScoreCutoffs.up (10*log u)
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr raw.1
  have ul : log u≤L N :=
    log_le_log up (show u≤2*D N by linarith only [high,dp])
  have cap : log (z:ℝ)≤Y := by
    have h := sched.2.2.2.2.2.2.1
    change (L N)^16≤H N at h
    have b5 := pow_le_pow_right₀ (by linarith only [sched.2.1] : 1≤L N) (by decide : 2≤16)
    have lo := mul_le_mul_of_nonneg_right sched.2.1 lz
    have d : log (z:ℝ)≤10*log u+log 2 := raw.2.2
    change (24/25:ℝ)*H N≤Y at YL
    nlinarith only [d,ul,h,b5,lo,YL,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),sched.2.1]
  have zY : z≤2^e := Nat.cast_le.mp ((log_le_log_iff zr
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))).mp cap)
  have zL : u^10≤(z:ℝ) := (log_le_log_iff (pow_pos up 10) zr).mp (by rw [log_pow];exact raw.2.1)
  have zH : log (z:ℝ)≤21*TiltedPrimeBand.L u := by
    have g := log_le_log up (show u≤8*u by linarith only [up])
    have m := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤8*u by linarith only [u8])
    have d : log (z:ℝ)≤10*log u+log 2 := raw.2.2
    change log u≤TiltedPrimeBand.L u at g
    change log 2≤TiltedPrimeBand.L u at m
    linarith only [g,m,d,log_nonneg (by norm_num : (1:ℝ)≤2)]
  refine ⟨?_,?_,?_,z,raw.1,zY,zL,zH⟩
  · intro j jp jN
    have jl := log_le_log (Nat.cast_pos.mpr jp) (Nat.cast_le.mpr jN)
    linarith only [logSize jp,jl,three,logN]
  · rw [log2Power,Nat.cast_add,Nat.cast_ofNat];exact cut
  · have b := mul_le_mul_of_nonneg_right (le_max_right (3:ℝ) F) (zero_le_one.trans logN)
    linarith only [b,charge]

open PhysicalPointTest SignedPhysicalScore OriginalUniformSignedScales

inductive Mode (e e' : ℕ) (ω : ℝ) (ω0 : 0<ω)
  | ordinary
  | octave (P : ℕ) (w : ℕ→ℝ) (lower : 2^e'≤P) (upper : 2*P≤2^e)
      (weights : ∀p∈CompleteBandMoment.band P,ω≤w p ∧ w p≤1)

def Mode.ask {e e' : ℕ} {ω : ℝ} {ω0 : 0<ω} : Mode e e' ω ω0→Request e'
  | .ordinary => .ordinary
  | .octave P w lower _ wt => .band P ω w lower ω0 wt

def Mode.edge {e e' : ℕ} {ω : ℝ} {ω0 : 0<ω} : Mode e e' ω ω0→ℕ
  | .ordinary => 1
  | .octave P _ _ _ _ => 2*P

theorem Mode.edgeBounds {e e' : ℕ} {ω : ℝ} {ω0 : 0<ω} (m : Mode e e' ω ω0) :
    0<m.edge ∧ m.edge≤2^e := by
  cases m with
  | ordinary =>
    change (0:ℕ)<1 ∧ 1≤2^e
    exact ⟨by decide,Nat.pow_pos (by decide)⟩
  | octave P w lower upper wt =>
    exact ⟨Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lower),upper⟩

theorem Mode.spectralParent {e e' : ℕ} {ω : ℝ} {ω0 : 0<ω} (m : Mode e e' ω ω0) :
    0<PhysicalProgressionMargin.parent (test m.ask) ∧
      PhysicalProgressionMargin.parent (test m.ask)≤2^e := by
  refine ⟨PhysicalProgressionMargin.parentPos _,?_⟩
  cases m with
  | ordinary =>
    change (1:ℕ)≤2^e
    exact Nat.pow_pos (by decide)
  | octave P w lower upper wt =>
    change P≤2^e
    omega

theorem Mode.parentBounds {e e' h p : ℕ} {ω : ℝ} {ω0 : 0<ω} (m : Mode e e' ω ω0)
    (hp : p∈parents m.ask h) : 0<p ∧ p≤2^e := by
  cases m with
  | ordinary => have h : p=1 := by simpa [Mode.ask,parents] using hp
                rw [h];exact ⟨by decide,Nat.pow_pos (by decide)⟩
  | octave P w lower upper wt =>
    have pg : p∈CompleteBandMoment.band P := (mem_filter.mp hp).1
    exact ⟨(mem_filter.mp pg).2.pos,(mem_Ioc.mp (mem_filter.mp pg).1).2.trans upper⟩

/-- Arithmetic inputs for the original signed cell at every fixed
main level. The physical premises concern the actual reflected
interval, determinant period and its untrimmed progression debt. -/
theorem retainedParameters (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (Cg ω : ℝ) (Cg1 : 1≤Cg) (ω0 : 0<ω) :
    ∃J : ℝ,0≤J ∧ ∀(v T u₀ : ℝ) (P₀ : ℕ),∀ᶠ N : ℕ in atTop,
    ∀(e e' deg h k K : ℕ) (w : SignedCellTransport.Window k)
      (m : Mode e e' ω ω0) (c : PositiveRetainedRectangle.Cell w h K e'),
    0<h → 0<K → h≤N → K≤N → c.ask=m.ask →
    let Y := levelY e'
    let r := exp (-(printedMeshCost N Cg deg))
    (24/25:ℝ)*H N≤Y → Y≤workScale N → (1:ℝ)≤deg → (deg:ℝ)≤2048*rootScale N →
    (∀p : ℕ,0<p → p≤2^e → log (p:ℝ)≤7*Y) →
    (∀p : ℕ,0<p → p≤2^e → 0<c.x ∧ rootScale N≤10*FixedContentBand.index e' c.x p ∧
      FixedContentBand.index e' c.x p≤3*rootScale N ∧
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e' c.x p) →
    r/4≤(w.len:ℝ)/c.x → (w.len:ℝ)/c.x≤2*r → log (K:ℝ)≤10*Y →
    rootScale N*Y≤2048*log ((w.len:ℝ)/w.period) → workScale N/2048≤c.debt →
    let u := FixedContentBand.index e' c.x m.edge
    u₀≤u ∧ 8≤u ∧ Nonempty (ScheduledSignedWindow.Parameters c N u Y
      (maxTilt 2048) J (power 2048) 2 v T P₀) := by
  obtain ⟨J,J0,phase⟩ := phaseCalibration 2048 2 Cg (by norm_num) (by norm_num) Cg1
  obtain ⟨l₀,correction⟩ := eventually_atTop.mp
    (CorrectedBandScale.reference (maxTilt 2048) (by norm_num [maxTilt]))
  let F := 112*(exp 5/ω)
  refine ⟨J,J0,?_⟩
  intro v T u₀ P₀
  filter_upwards [phase v T,bandRoom 2048 (by norm_num) P₀,integerCaps 2048 F (by norm_num),
    printedMeshRange 2048 Cg (by norm_num) Cg1,
    bandReference rh grh 2048 ω (966/1000) (34/1000) (by norm_num) ω0 (by norm_num),
    scaleTop.eventually_ge_atTop (max 1024 (10*max u₀ l₀)),
    lamTop.eventually_ge_atTop 8,geometry] with N one room caps mesh refcap large lamBig geo
  intro e e' deg h k K w m c hp Kp hn Kn co Y r Ylow Yhigh ld ud plog pAnchor rL rU Klog long debt u
  let y : ℕ := 2^e'
  let a := rootScale N
  let G : ℝ := 2*(c.x:ℝ)*y*K/w.len
  let γ := tilt e' u
  let z := IntegerPhaseDenominator.z N
  let U := IntegerPhaseDenominator.U N 2
  let cost := printedMeshCost N Cg deg
  obtain ⟨xp,uLo,uHi,_⟩ := pAnchor m.edge m.edgeBounds.1 m.edgeBounds.2
  change a≤10*u at uLo
  change u≤3*a at uHi
  have a8 : 1024≤a := (le_max_left _ _).trans large
  have aP : 0<a := by linarith only [a8]
  have work0 : 0≤workScale N := mul_nonneg aP.le
    (mul_nonneg aP.le (zero_le_one.trans geo.2.1))
  have ah : a*lam N=H N := rfl
  have h1 : 1≤H N := one_le_mul_of_one_le_of_one_le
    (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Y1 : 1≤Y := by
    have b := mul_le_mul_of_nonneg_left geo.2.1 aP.le
    rw [mul_one,ah] at b
    linarith only [b,Ylow,a8]
  have Yp := zero_lt_one.trans_le Y1
  have ay : a≤Y := by
    have b := mul_le_mul_of_nonneg_left lamBig aP.le
    rw [ah] at b
    linarith only [b,Ylow,aP.le]
  have u8 : 8≤u := by linarith only [uLo,a8]
  have up := zero_lt_one.trans_le ((by norm_num : (1:ℝ)≤8).trans u8)
  have u₀u : u₀≤u := by
    have b := (le_max_right 1024 (10*max u₀ l₀)).trans large
    linarith only [b,uLo,le_max_left u₀ l₀]
  have l₀u : l₀≤u := by
    have b := (le_max_right 1024 (10*max u₀ l₀)).trans large
    linarith only [b,uLo,le_max_right u₀ l₀]
  have al : a≤2048*u := by linarith only [uLo,up]
  have au : u≤2048*a := by linarith only [uHi,aP]
  have Hl : H N≤2048*Y := by linarith only [Ylow,Yp.le]
  have Yu : Y≤2048*workScale N := Yhigh.trans (le_mul_of_one_le_left work0 (by norm_num))
  have xreal : 0<(c.x:ℝ) := Nat.cast_pos.mpr xp
  have lp : 0<w.len := (Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide
  have lr : 0<(w.len:ℝ) := Nat.cast_pos.mpr lp
  have kr : 0<(K:ℝ) := Nat.cast_pos.mpr Kp
  have yr : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have Gr : 0<G := div_pos (mul_pos (mul_pos (mul_pos (by norm_num) xreal) yr) kr) lr
  have rp : 0<r := exp_pos _
  have halfWide : a≤2048*a := le_mul_of_one_le_left aP.le (by norm_num)
  obtain ⟨rMin,rMax⟩ := mesh deg a r ld ud halfWide halfWide
    (div_le_self rp.le (by norm_num)) (le_mul_of_one_le_left rp.le (by norm_num))
  have costA : cost≤a := by
    have t := neg_le_neg_iff.mp (exp_le_exp.mp rMin)
    change cost≤a^(3/5:ℝ) at t
    exact t.trans ((rpow_le_rpow_of_exponent_le (one_le_rpow geo.1 (by norm_num))
      (by norm_num : (3/5:ℝ)≤1)).trans_eq (rpow_one a))
  have r8 : r≤1/8 := rMax.trans (one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (8:ℝ)≤1024).trans a8))
  have fits : 4*(w.len:ℝ)≤c.x := by
    have le := (div_le_iff₀ xreal).mp rU
    have paid := mul_le_mul_of_nonneg_right r8 xreal.le
    linarith only [le,paid]
  have Glog : log G≤2048*Y := by
    have width := log_le_log (div_pos rp (by norm_num)) rL
    change log (exp (-cost)/4)≤log ((w.len:ℝ)/c.x) at width
    rw [log_div (exp_ne_zero _) (by norm_num),log_exp,log_div lr.ne' xreal.ne'] at width
    have z2 : 0<(2:ℝ)*(c.x:ℝ) := mul_pos (by norm_num) xreal
    have z3 := mul_pos z2 yr
    dsimp only [G]
    rw [log_div (mul_pos z3 kr).ne' lr.ne',log_mul z3.ne' kr.ne',log_mul z2.ne' yr.ne',
      log_mul (by norm_num) xreal.ne']
    change log 2+log (c.x:ℝ)+Y+log (K:ℝ)-log (w.len:ℝ)≤2048*Y
    linarith only [width,Klog,costA,ay,Y1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have phaseAt (p : ℕ) (uV : u≤FixedContentBand.index e' c.x p)
      (Vu : FixedContentBand.index e' c.x p≤2*u) :=
    one e' c.x w.len p u G deg al au Hl Yu ld ud Glog rL rU uV Vu
  have dummy := phaseAt m.edge le_rfl (by linarith only [up] : u≤2*u)
  obtain ⟨bits,core,_,_,_,_,_⟩ := dummy
  have pBounds (p : ℕ) (pj : p∈parents m.ask h) :
      u≤FixedContentBand.index e' c.x p ∧ FixedContentBand.index e' c.x p≤2*u := by
    cases m with
    | ordinary =>
      have h : p=1 := by simpa [Mode.ask,parents] using pj
      subst p
      exact ⟨le_rfl,by change u≤2*u;linarith only [up]⟩
    | octave P w lo hi wt =>
      exact bandIndices xp ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
        (mem_filter.mp pj).1 Y1 ((by norm_num : (1:ℝ)≤8).trans u8)
  have phases (p : ℕ) (pj : p∈parents m.ask h) := phaseAt p (pBounds p pj).1 (pBounds p pj).2
  have wlen : a*Y≤2048*log (w.len:ℝ) := by
    have m1 : (1:ℝ)≤w.period := Nat.one_le_cast.mpr w.pp
    have lu := log_le_log (div_pos lr (Nat.cast_pos.mpr w.pp)) (div_le_self lr.le m1)
    exact long.trans (mul_le_mul_of_nonneg_left lu (by norm_num))
  have ready : AllAnglePointCount.ready m.ask v P₀ h K c.x w.len G γ := by
    cases m with
    | ordinary => exact (phases 1 (by simp [Mode.ask,parents])).2.2.1
    | octave P weight lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have r := room e' h K P w.len Hl hp hn Kp lo lp
        (by change _≤2048*Y; linarith only [Klog,Yp.le])
        (by change _≤2048*Y; linarith only [plog (2*P) pp hi,Yp.le]) wlen
      refine ⟨r.1,r.2.1,r.2.2,?_⟩
      intro p pj
      exact (phases p pj).2.2.1
  obtain ⟨per,ybits,bandbit,localZ,zp,zy,zl,zh⟩ := caps e' u al core.comparable.upper u8 Ylow Yhigh
  have hbits := per h hp hn
  have kbits := per K Kp Kn
  have bandFactor : AllAnglePointCount.factor m.ask K≤2*u^8 := by
    have oneU : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
    cases m with
    | ordinary =>
      change 1≤2*u^8
      exact (one_le_pow₀ (n := 8) oneU).trans
        (le_mul_of_one_le_left (pow_nonneg up.le 8) (by norm_num))
    | octave P weight lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have id : a*workScale N=log (N:ℝ) := ShortDescent.workIdentity N
        (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
      have wN := (le_mul_of_one_le_left work0 ((by norm_num : (1:ℝ)≤1024).trans a8))
      rw [id] at wN
      have pwork : log ((2*P:ℕ):ℝ)≤7*log (N:ℝ) :=
        (plog (2*P) pp hi).trans (mul_le_mul_of_nonneg_left (Yhigh.trans wN) (by norm_num))
      have mul0 : 0≤CompleteBandMoment.multiplier P ω := by
        unfold CompleteBandMoment.multiplier
        exact mul_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (div_nonneg (exp_pos _).le ω0.le)
      have mul1 : CompleteBandMoment.multiplier P ω≤u^4 := by
        have t := mul_le_mul_of_nonneg_right pwork
          (show 0≤16*(exp 5/ω) from mul_nonneg (by norm_num) (div_nonneg (exp_pos _).le ω0.le))
        unfold CompleteBandMoment.multiplier
        change F*log (N:ℝ)≤u^4 at bandbit
        dsimp only [F] at bandbit
        linarith only [t,bandbit]
      have tb := mul_le_mul kbits mul1 mul0 (pow_nonneg up.le 4)
      change 1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω≤2*u^8
      nlinarith only [tb,one_le_pow₀ (n := 8) oneU]
  have allParent : ∀p∈parents m.ask h,
      Scale T (ScaleUnitSieve.tau z) e' c.x w.len z (IntegerPhaseDenominator.ν N) U p ∧
      u≤FixedContentBand.index e' c.x p ∧ FixedContentBand.index e' c.x p≤2*u ∧
        1/2≤FixedContentBand.beta e' c.x p ∧ FixedContentBand.beta e' c.x p≤1 ∧
        1-FixedContentBand.beta e' c.x p≤maxTilt 2048/u := by
    intro p pj
    exact ⟨(phases p pj).2.2.2.1,(pBounds p pj).1,(pBounds p pj).2,(phases p pj).2.2.2.2⟩
  have each (p : ℕ) (pj : p∈parents m.ask h) :
      exp (-(966/1000:ℝ)*H N)≤FixedContentBand.dens e' c.x p := by
    exact (pAnchor p (m.parentBounds pj).1 (m.parentBounds pj).2).2.2.2
  have raw : exp (-(H N))≤ref m.ask c.x h := by
    cases m with
    | ordinary =>
      have p := each 1 (by simp [Mode.ask,parents])
      exact (exp_le_exp.mpr (by linarith only [h1])).trans p
    | octave P weight lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have log := (plog (2*P) pp hi).trans (mul_le_mul_of_nonneg_left Yhigh (by norm_num))
      have z := refcap e' c.x h P weight lo wt hp hn Hl
        (log.trans (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ)≤2048) work0))
        (fun p pj => by simpa only [neg_mul] using each p pj)
      convert z using 2 <;> first | rfl | ring
  have adjust := correction u l₀u e' c.x h localZ m.ask hp zp zy zl zh hbits
    (fun p pj => ⟨(allParent p pj).2.2.2.1,(allParent p pj).2.2.2.2⟩)
  have corrected : exp (-(2*H N))≤correctedRef m.ask h c.x := by
    have twice := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp
      ((log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by linarith only [h1]))
    have p := mul_le_mul_of_nonneg_right twice (exp_pos (-(2*H N))).le
    rw [←exp_add,show H N+ -(2*H N)= -H N by ring] at p
    linarith only [p,raw,adjust]
  have paid := core.width (log ((w.len:ℝ)/w.period)) long
  have spec := core.discrepancy.trans debt
  refine ⟨u₀u,u8,⟨⟨G,γ,localZ,bits,core.comparable.upper,core.comparable.logUpper,core.logCutoff,
    paid,core.comparable.score,core.inside,fits,le_rfl,?_,core.comparable.small,core.comparable.large,
      hbits,kbits,ybits,core.cap G Gr Glog,?_,⟨zp,zy,zl,zh⟩,?_,core.comparable.smallRange,
      core.comparable.largeRange,?_,spec⟩⟩⟩
  · rwa [co]
  · rwa [co]
  · rwa [co]
  · rwa [co]

theorem mainParameters (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C Cg ω : ℝ) (C0 : 0≤C) (Cg1 : 1≤Cg) (ω0 : 0<ω) :
    ∃J : ℝ,0≤J ∧ ∀(v T u₀ : ℝ) (P₀ : ℕ),∀ᶠ N : ℕ in atTop,
    ∀(e q h b k K : ℕ) (θ t l : ℝ) (w : SignedCellTransport.Window k)
      (m : Mode e (next N e θ) ω ω0) (c : PositiveRetainedRectangle.Cell w h K (next N e θ)),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<K → h≤N → K≤N → c.ask=m.ask → c.x=⌊l⌋₊ →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let Y := logCut N e θ
    let y : ℕ := 2^next N e θ
    let r := exp (-(printedMeshCost N Cg (mainDegree N)))
    X/(2*(y:ℝ)^C)≤l → l≤X →
    r/4≤(w.len:ℝ)/c.x → (w.len:ℝ)/c.x≤2*r →
    log (K:ℝ)≤10*Y →
    rootScale N*Y≤2048*log ((w.len:ℝ)/w.period) →
    workScale N/2048≤c.debt →
    let u := FixedContentBand.index (next N e θ) c.x m.edge
    u₀≤u ∧ 8≤u ∧ Nonempty (ScheduledSignedWindow.Parameters c N u Y
      (maxTilt 2048) J (power 2048) 2 v T P₀) := by
  obtain ⟨J,J0,uniform⟩ := retainedParameters rh grh Cg ω Cg1 ω0
  refine ⟨J,J0,?_⟩
  intro v T u₀ P₀
  filter_upwards [uniform v T u₀ P₀,dividedAnchors rh C C0,cutBounds,MainInternalPhysicalScale.bounds,
    timeTop.eventually_gt_atTop 0,scaleTop.eventually_gt_atTop 0]
    with N use anchors cut dims Hp xp
  intro e q h b k K θ t l w m c elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1
    Kp hn Kn co cx X Y y r near far rL rU Klog long debt u
  obtain ⟨Ylow,Yhigh,form⟩ := cut e θ θ0 nextLe ehi
  have yp : 0≤Y := (mul_nonneg (by norm_num : (0:ℝ)≤24/25) Hp.le).trans Ylow
  have ld : (1:ℝ)≤mainDegree N :=
    Nat.one_le_cast.mpr ((by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1)
  have ud : (mainDegree N:ℝ)≤2048*rootScale N := by linarith only [dims.degreeHigh,xp]
  have plog (p : ℕ) (pp : 0<p) (pY : p≤2^e) : log (p:ℝ)≤7*Y := by
    have logp := log_le_log (Nat.cast_pos.mpr pp : (0:ℝ)<p) (Nat.cast_le.mpr pY)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at logp
    have a := mul_le_mul_of_nonneg_right θhi yp
    have g₁ : 0≤((5099/10000:ℝ)*baseBits N)*log 2 := mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (log_nonneg (by norm_num : (1:ℝ)≤2))
    have g₂ : 0≤(FifthWindowCase.interior*(timeBits N:ℝ))*log 2 :=
      mul_nonneg (mul_nonneg (by norm_num [FifthWindowCase.interior]) (Nat.cast_nonneg _))
        (log_nonneg (by norm_num : (1:ℝ)≤2))
    change _≤θ*Y at form
    nlinarith only [logp,form,a,g₁,g₂,yp]
  apply use e (next N e θ) (mainDegree N) h k K w m c hp Kp hn Kn co Ylow Yhigh ld ud plog _ rL rU Klog long debt
  intro p pp pY
  have z := anchors e q h b p θ t l elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1 pp pY near far
  rw [←cx] at z
  exact ⟨z.1,z.2.2.1,z.2.2.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num : (289/100:ℝ)≤3) xp.le),z.2.2.2.2⟩

/-- Compare a retained local reference to the original outer integer
anchor using the actual divided saddles at this main level. -/
theorem radialFromIndices (C vr : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e x p : ℕ) (X : ℝ),0<X → 0<x → 0<p → p≤x →
    let Y := levelY e
    let y : ℕ := 2^e
    let u := FixedContentBand.index e ⌊X⌋₊ p
    (24/25:ℝ)*H N≤Y → Y≤workScale N → rootScale N≤10*u → u≤3*rootScale N →
    X/(2*(y:ℝ)^C)≤(x:ℝ) → (x:ℝ)≤X →
    RadialReferenceCharge.RangeAt vr (log (((⌊X⌋₊:ℕ):ℝ)/x))
      (32*(C+1)*L N) e ⌊X⌋₊ x p := by
  have reserve := Dtop.eventually (TiltedLimits.powers 1024 (1/3) 1 (by norm_num))
  filter_upwards [saddleScale 20 vr (by norm_num),geometry,reserve,Ltop.eventually_ge_atTop (100*(C+2)),
    timeTop.eventually_ge_atTop 100] with N saddle geom reserve large bigH
  intro e' x p X Xp xp pp hp' Y y u Ylow Yhigh uL uH lower upper
  let a := rootScale N
  let z : ℕ := ⌊X⌋₊
  have yr : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have zp : 0<z := xp.trans_le (Nat.le_floor upper)
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have xz : x≤z := Nat.le_floor upper
  have ap : 0<a := rpow_pos_of_pos (zero_lt_one.trans_le geom.1) _
  have hp0 : 0<H N := mul_pos ap (zero_lt_one.trans_le geom.2.1)
  have W0 : 0≤workScale N := mul_nonneg ap.le hp0.le
  have Y1 : 1≤Y := by
    change (24/25:ℝ)*H N≤Y at Ylow
    linarith only [Ylow,bigH]
  have Yp := zero_lt_one.trans_le Y1
  have ρ : 0<u := by
    change a≤10*u at uL
    linarith only [uL,ap]
  have u20 : a≤20*u := by
    change a≤10*u at uL
    linarith only [uL,ρ]
  have v20 : u≤20*a := by
    change u≤3*a at uH
    linarith only [uH,ap]
  have k₁ : H N≤20*Y := by
    change (24/25:ℝ)*H N≤Y at Ylow
    linarith only [Ylow,Yp.le]
  have k₂ : Y≤20*workScale N := Yhigh.trans (le_mul_of_one_le_left W0 (by norm_num))
  obtain ⟨_,old,lo,hi,_,bU,steep⟩ := saddle e' u u20 v20 k₁ k₂
  have ylog : log (y:ℝ)=Y := rfl
  let J := log ((z:ℝ)/x)
  have s : 0≤J := log_nonneg ((one_le_div xr).mpr (Nat.cast_le.mpr xz))
  have span : J≤(C+1)*Y := by
    have le := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yr C))).mp lower
    have fit : (z:ℝ)/x≤2*(y:ℝ)^C := (div_le_iff₀ xr).mpr ((Nat.floor_le Xp.le).trans (le.trans_eq (by ring)))
    have l := log_le_log (div_pos zr xr) fit
    rw [log_mul (by norm_num) (rpow_pos_of_pos yr C).ne',log_rpow yr,ylog] at l
    linarith only [l,Y1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have Ulog : TiltedPrimeBand.L u≤L N := by
    rw [rpow_one] at reserve
    change 1024*a≤D N at reserve
    exact log_le_log (mul_pos (by norm_num) ρ) (by
      change 8*u≤2*D N
      linarith only [v20,reserve,ap.le])
  have logLarge : 2*(C+1)≤(TiltedPrimeBand.L u)^5 := by
    have small : L N≤5*TiltedPrimeBand.L u := by
      have l := log_le_log ap u20
      change log a≤log (20*u) at l
      rw [log_mul (by norm_num) ρ.ne'] at l
      have ae : log a=log (D N)/3 := by
        change log ((D N)^(1/3:ℝ))=_
        rw [log_rpow (zero_lt_one.trans_le geom.1)]
        ring
      have le : L N=log 2+log (D N) :=
        log_mul (by norm_num) (zero_lt_one.trans_le geom.1).ne'
      have v : TiltedPrimeBand.L u=log 8+log u := log_mul (by norm_num) ρ.ne'
      linarith only [l,ae,le,v,large,C0,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<20),
        log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_nonneg (by norm_num : (1:ℝ)≤8)]
    have big : 2*(C+1)≤TiltedPrimeBand.L u := by linarith only [small,large,C0]
    exact big.trans (le_self_pow₀ (by linarith only [big,C0]) (by decide : 5≠0))
  have drift : (1-FixedContentBand.beta e' z p)*J≤32*(C+1)*L N := by
    have eq : u*Y=log ((z:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
    change (1-SmoothRatios.saddle e' (u*Y))*Y≤32*TiltedPrimeBand.L u at steep
    rw [eq] at steep
    have b := (show 0≤1-FixedContentBand.beta e' z p by
      change SmoothRatios.saddle e' (u*Y)≤1 at bU
      rw [eq] at bU
      exact sub_nonneg.mpr bU)
    have first := mul_le_mul_of_nonneg_left span b
    have second := mul_le_mul_of_nonneg_right steep (by linarith only [C0] : 0≤C+1)
    have third := mul_le_mul_of_nonneg_left Ulog (by linarith only [C0] : 0≤32*(C+1))
    change (1-FixedContentBand.beta e' z p)*Y*(C+1)≤_ at second
    calc
      _ ≤ (1-FixedContentBand.beta e' z p)*((C+1)*Y) := first
      _ = (1-FixedContentBand.beta e' z p)*Y*(C+1) := by ring
      _ ≤ 32*TiltedPrimeBand.L u*(C+1) := second
      _ = 32*(C+1)*TiltedPrimeBand.L u := by ring
      _ ≤ _ := third
  refine ⟨pp,hp',old,lo,hi,?_,drift⟩
  change |J|≤Y*(TiltedPrimeBand.L u)^5/2
  rw [abs_of_nonneg s]
  have b := mul_le_mul_of_nonneg_left logLarge Yp.le
  nlinarith only [b,span]

theorem radialAt (rh : RiemannHypothesis) (C vr : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b p x : ℕ) (θ t : ℝ),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<p → p≤2^e →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let y : ℕ := 2^next N e θ
    X/(2*(y:ℝ)^C)≤(x:ℝ) → (x:ℝ)≤X →
    0<⌊X⌋₊ ∧ RadialReferenceCharge.RangeAt vr (log (((⌊X⌋₊:ℕ):ℝ)/x))
      (32*(C+1)*L N) (next N e θ) ⌊X⌋₊ x p := by
  filter_upwards [radialFromIndices C vr C0,dividedAnchors rh C C0,outerRange,cutBounds,scaleTop.eventually_ge_atTop 0]
    with N use anchors outer cut xp
  intro e q h b p x θ t elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1 pp pY X y lower upper
  obtain ⟨Xp,_,_⟩ := outer e q h b θ t elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1
  have size : 1≤2*(y:ℝ)^C := (by norm_num : (1:ℝ)≤2).trans
    (le_mul_of_one_le_right (by norm_num) (one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide))) C0))
  have help (l : ℝ) := anchors e q h b p θ t l elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1 pp pY
  obtain ⟨zp,_,uL,uH,_⟩ := help X (div_le_self Xp.le size) le_rfl
  obtain ⟨xxp,px,_,_,_⟩ := help x lower upper
  obtain ⟨Ylow,Yhigh,_⟩ := cut e θ θ0 nextLe ehi
  exact ⟨zp,use (next N e θ) x p X Xp (by simpa using xxp) pp (by simpa using px) Ylow Yhigh uL
    (uH.trans (mul_le_mul_of_nonneg_right (by norm_num : (289/100:ℝ)≤3) xp)) lower upper⟩


theorem outerReference (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (ω : ℝ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b : ℕ) (θ t : ℝ) (m : Mode e (next N e θ) ω ω0),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e →
    0<q → q≤2^e → 0<h → h≤M N*internalWidth N e → h≤N →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    0<⌊X⌋₊ ∧ exp (-(968/1000:ℝ)*H N)≤ref m.ask ⌊X⌋₊ h ∧
    (m.ask=.ordinary → exp (-(966/1000:ℝ)*H N)≤ref m.ask ⌊X⌋₊ h) := by
  filter_upwards [dividedAnchors rh 0 (by norm_num),outerRange,cutBounds,geometry,
    bandReference rh grh 2048 ω (966/1000) (2/1000) (by norm_num) ω0 (by norm_num)]
    with N anchors outer cut geo band
  intro e q h b θ t m elo ehi θ0 θhi nextLe qp qY hp hV hN bL bU t0 t1 X
  let Y := logCut N e θ
  let e' := next N e θ
  have ⟨Xp,_,_⟩ := outer e q h b θ t elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1
  have one (p : ℕ) (pp : 0<p) (pY : p≤2^e) :=
    anchors e q h b p θ t X elo ehi θ0 θhi nextLe qp qY hp hV bL bU t0 t1 pp pY
      (by simpa only [rpow_zero,mul_one] using div_le_self Xp.le (by norm_num : (1:ℝ)≤2)) le_rfl
  have X0 : 0<⌊X⌋₊ := (one m.edge m.edgeBounds.1 m.edgeBounds.2).1
  have ⟨low,high,form⟩ := cut e θ θ0 nextLe ehi
  change (24/25:ℝ)*H N≤Y at low
  have h0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  have Y0 : 0≤Y := (mul_nonneg (by norm_num) h0).trans low
  have plog (p : ℕ) (pp : 0<p) (pY : p≤2^e) : log (p:ℝ)≤7*Y := by
    have z := log_le_log (Nat.cast_pos.mpr pp : (0:ℝ)<p) (Nat.cast_le.mpr pY)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at z
    have a := mul_le_mul_of_nonneg_right θhi Y0
    have b₁ : 0≤((5099/10000:ℝ)*baseBits N)*log 2 := mul_nonneg
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (log_nonneg (by norm_num))
    have b₂ : 0≤(FifthWindowCase.interior*(timeBits N:ℝ))*log 2 := mul_nonneg
      (mul_nonneg (by norm_num [FifthWindowCase.interior]) (Nat.cast_nonneg _)) (log_nonneg (by norm_num))
    change _≤θ*Y at form
    nlinarith only [z,a,b₁,b₂,form,Y0]
  refine ⟨X0,?_⟩
  cases m with
  | ordinary =>
    have pr := (one 1 (by decide) (Nat.pow_pos (by decide : 0<(2:ℕ)))).2.2.2.2
    exact ⟨(exp_le_exp.mpr (by linarith only [h0])).trans pr,fun _ => pr⟩
  | octave P weight lo hi wt =>
    have pr := (Mode.octave P weight lo hi wt : Mode e e' ω ω0).edgeBounds.1
    have range : H N≤2048*levelY e' := by change H N≤2048*Y; linarith only [low,Y0]
    have W0 : 0≤workScale N := Y0.trans high
    have L := (plog (2*P) pr hi).trans (mul_le_mul_of_nonneg_left high (by norm_num))
    have lower := band e' ⌊X⌋₊ h P weight lo wt hp hN range
      (L.trans (mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ)≤2048) W0))
      (fun p pj => by
        have bound := (Mode.octave P weight lo hi wt : Mode e e' ω ω0).parentBounds (h:=h) pj
        simpa only [neg_mul] using (one p bound.1 bound.2).2.2.2.2)
    refine ⟨?_,?_⟩
    · convert lower using 2 <;> first | rfl | ring
    · intro no
      cases no

end OriginalMainCalibration

#print axioms OriginalMainCalibration.dividedAnchors
#print axioms OriginalMainCalibration.bandReference
#print axioms OriginalMainCalibration.integerCaps
#print axioms OriginalMainCalibration.retainedParameters
#print axioms OriginalMainCalibration.radialFromIndices
#print axioms OriginalMainCalibration.mainParameters
#print axioms OriginalMainCalibration.radialAt
#print axioms OriginalMainCalibration.outerReference
