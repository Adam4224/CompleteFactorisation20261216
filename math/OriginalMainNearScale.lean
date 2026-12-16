module

public import OriginalMainPhysicalVolume
public import Mathlib.Data.Nat.Size
public import AllAngleGaussianField

@[expose] public section

/-! Astra 6.2. An original main Gaussian row pays the parent surcharge
at its actual conditional width, including the nearly parallel case. -/
noncomputable section
namespace OriginalMainNearScale

open Filter Real Finset IntegerInputScales OriginalUniformSignedScales
open FifthOwnRationalPopulation (rootScale workScale scaleTop timeTop)
open PhysicalCentralRows PhysicalPointTest
open FifthWindowCase MainInternalRational MainInternalPhysicalEndpoint FifthIncomingNormalization
open OriginalMainCalibration SignedPhysicalScore
open scoped Topology Classical

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem rowLengths (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(m P K : ℕ) (T τ f Y : ℝ) {e : ℕ} (o : Request e),
    0<m → K≤m → 0<T → 0<τ → τ≤f → f≤1 → 0≤Y → P=PhysicalProgressionMargin.parent (test o) →
    let R := (N.size:ℝ)
    let X := 8*R^11*T
    let S := f*T
    let len := length (R*S)
    (workScale N+rootScale N*Y)/10≤15*log X-33*log ((m:ℝ)/τ)-15*log (P:ℝ) →
    1≤S ∧ 2*m≤len ∧ 2*(K*(2*P))≤len ∧ rootScale N*Y≤2048*log (len:ℝ) ∧
    (∀ x : ℕ,((x+len:ℕ):ℝ)≤X →
      PhysicalSignedPhase.discrepancy (test o) C m x len≤((len:ℝ)/m)*exp (-H N)/2) := by
  filter_upwards [geometry,scaleTop.eventually_ge_atTop 51200,
    timeTop.eventually_ge_atTop (max 1 (log (4*C)+1)),
    InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)]
    with N geo big bigH input np
  intro m P K T τ f Y e o mp Km Tp τp τf f1 Y0 parent R X S len strict
  have Hp : 0<H N := zero_lt_one.trans_le ((le_max_left _ _).trans bigH)
  have H1 := (le_max_left (1:ℝ) _).trans bigH
  have Wpay : 51200*H N≤workScale N := mul_le_mul_of_nonneg_right big Hp.le
  have fp := τp.trans_le τf
  have τ1 := τf.trans f1
  have R1 : 1≤R := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have Rp := zero_lt_one.trans_le R1
  have logR : log R≤3*lam N := by
    change 1≤log (N:ℝ) at input
    have b : R≤3*log (N:ℝ) := by dsimp only [R];linarith only [logSize np,input]
    have a := log_le_log Rp b
    rw [log_mul (by norm_num) (zero_lt_one.trans_le input).ne'] at a
    change log R≤log 3+lam N at a
    linarith only [a,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1)
    (one_le_rpow geo.1 (by norm_num : (0:ℝ)≤1/3))
  let trim := log (8*R^11)
  have trimP : 0<8*R^11 := mul_pos (by norm_num) (pow_pos Rp 11)
  have trimB : trim≤40*H N := by
    dsimp only [trim]
    rw [log_mul (by norm_num) (pow_pos Rp 11).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [logR,lamH,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have mr : 0<(m:ℝ) := Nat.cast_pos.mpr mp
  have pr : 0<(P:ℝ) := Nat.cast_pos.mpr (parent.symm ▸ PhysicalProgressionMargin.parentPos (test o))
  have Sp : 0<S := mul_pos fp Tp
  have Xp : 0<X := mul_pos trimP Tp
  have lSp : S≤(len:ℝ) := by
    have a := Nat.le_ceil (2*(R*S))
    have b := mul_le_mul_of_nonneg_right R1 Sp.le
    change _≤(⌈2*(R*S)⌉₊:ℝ) at a
    change S≤((⌈2*(R*S)⌉₊+2:ℕ):ℝ)
    rw [Nat.cast_add]
    linarith only [a,b,Sp.le]
  have lp := Sp.trans_le lSp
  have Tlog : log X=trim+log T := log_mul trimP.ne' Tp.ne'
  have Slog : log S=log f+log T := log_mul fp.ne' Tp.ne'
  have lm := log_natCast_nonneg m
  have lP := log_natCast_nonneg P
  have tlog := log_nonpos τp.le τ1
  have toF := log_le_log τp τf
  have Ypos := mul_nonneg (by linarith only [big] : 0≤rootScale N) Y0
  have period : log (m:ℝ)-log τ=log ((m:ℝ)/τ) := (log_div mr.ne' τp.ne').symm
  rw [←period] at strict
  have lRoom : log (m:ℝ)+log (P:ℝ)+10≤log S := by linarith only [strict,Tlog,Slog,trimB,Wpay,H1,lm,tlog,toF,Ypos]
  have S1 : 1≤S := by
    apply (log_le_log_iff zero_lt_one Sp).mp
    rw [log_one]
    linarith only [lRoom,lm,lP]
  have fit : 4*(m:ℝ)*P≤(len:ℝ) := by
    apply (log_le_log_iff (mul_pos (mul_pos (by norm_num) mr) pr) lp).mp
    rw [log_mul (mul_pos (by norm_num) mr).ne' pr.ne',log_mul (by norm_num) mr.ne']
    linarith only [lRoom,log_le_log Sp lSp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have P1 : (1:ℝ)≤P := Nat.one_le_cast.mpr (Nat.cast_pos.mp pr)
  have len₂ : 2*m≤len := by
    exact_mod_cast (show 2*(m:ℝ)≤len by nlinarith only [fit,mul_le_mul_of_nonneg_left P1 mr.le,mr.le])
  have len₄ : 2*(K*(2*P))≤len := by
    have c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Km : (K:ℝ)≤m) pr.le
    have r : (2:ℝ)*((K:ℝ)*(2*(P:ℝ)))≤len := by nlinarith only [c,fit]
    exact_mod_cast r
  have long : rootScale N*Y≤2048*log (len:ℝ) := by
    linarith only [strict,Tlog,Slog,trimB,Wpay,H1,lm,lP,tlog,toF,Ypos,log_le_log Sp lSp]
  refine ⟨S1,len₂,len₄,long,?_⟩
  intro x xX
  have lenPos := Nat.cast_pos.mp lp
  have endp : 0<((x+len:ℕ):ℝ) := Nat.cast_pos.mpr (lenPos.trans_le (Nat.le_add_left len x))
  have score : log (m:ℝ)*(1/32)+log ((x+len:ℕ):ℝ)*(17/32)+log (P:ℝ)*(15/32)+
      log (m:ℝ)-log (len:ℝ)≤ -(workScale N/640) := by
    linarith only [strict,Tlog,Slog,trimB,Wpay,Hp,lm,tlog,toF,Ypos,log_le_log Sp lSp,
      log_le_log endp xX]
  have cP : 2*C*exp (-(workScale N/640))≤exp (-H N)/2 := by
    rcases C0.eq_or_lt with z | pos
    · rw [←z, mul_zero,zero_mul]
      exact (half_pos (exp_pos _)).le
    · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have co : 0<4*C := mul_pos (by norm_num) pos
      rw [show 2*C*exp (-(workScale N/640))*2=4*C*exp (-(workScale N/640)) by ring]
      rw [←log_le_log_iff (mul_pos co (exp_pos _)) (exp_pos _),log_mul co.ne' (exp_ne_zero _),log_exp,log_exp]
      linarith only [(le_max_right (1:ℝ) _).trans bigH,Wpay,Hp]
  let E := PhysicalSignedPhase.discrepancy (test o) C m x len
  have Eq : E*((m:ℝ)/len)=2*C*exp (log (m:ℝ)*(1/32)+log ((x+len:ℕ):ℝ)*(17/32)+
      log (P:ℝ)*(15/32)+log (m:ℝ)-log (len:ℝ)) := by
    dsimp only [E,PhysicalSignedPhase.discrepancy,SmoothPrefixTransfer.loss]
    rw [PhysicalProgressionMargin.surcharge,←parent]
    rw [rpow_def_of_pos mr,rpow_def_of_pos endp,rpow_def_of_pos pr,exp_sub,exp_add,exp_add,exp_add,exp_log mr,exp_log lp]
    norm_num
    ring
  have p : E*((m:ℝ)/len)≤exp (-H N)/2 := Eq.le.trans
    ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr score) (mul_nonneg (by norm_num) C0)).trans cP)
  calc
    E = (E*((m:ℝ)/len))*((len:ℝ)/m) := by field_simp [mr.ne',lp.ne']
    _ ≤ (exp (-H N)/2)*((len:ℝ)/m) := mul_le_mul_of_nonneg_right p (div_nonneg lp.le mr.le)
    _ = _ := by ring

theorem centralPrice {e h K k X : ℕ} (o : Request e) (C R S c G γ d P : ℝ)
    (R0 : 0≤R) (S1 : 1≤S) (d0 : 0≤d) (P0 : 0≤P) (hp : 0<h) (kp : 0<k)
    (cap : AllAnglePointCount.cap o h K X G γ≤P*d) :
    let len := length (R*S)
    let m := h*k
    2*m≤len →
    PhysicalSignedPhase.discrepancy (test o) C m (start c (R*S)) len≤((len:ℝ)/m)*d/2 →
    PhysicalSignedPhase.discrepancy (test o) C m (start (-c) (R*S)) len≤((len:ℝ)/m)*d/2 →
    2*(3*(len:ℝ)/(2*(m:ℝ))+2)*AllAnglePointCount.cap o h K X G γ+
      PhysicalSignedPhase.discrepancy (test o) C m (start c (R*S)) len+
      PhysicalSignedPhase.discrepancy (test o) C m (start (-c) (R*S)) len≤
      S/(m:ℝ)*FifthSourcePositiveRows.allowance R P d := by
  intro len m wide d₁ d₂
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have q : 2≤(len:ℝ)/m := (le_div_iff₀ mp).mpr (by exact_mod_cast wide)
  have n : 0≤2*(3*(len:ℝ)/(2*(m:ℝ))+2) := by positivity
  have b : 2*(3*(len:ℝ)/(2*(m:ℝ))+2)≤5*((len:ℝ)/m) := by
    rw [show 3*(len:ℝ)/(2*(m:ℝ))=(3/2:ℝ)*((len:ℝ)/m) by field_simp]
    linarith only [q]
  have c₁ := (mul_le_mul_of_nonneg_left cap n).trans (mul_le_mul_of_nonneg_right b (mul_nonneg P0 d0))
  have lenCap : (len:ℝ)≤(2*R+3)*S := by
    have a := Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ)≤2) (mul_nonneg R0 (zero_le_one.trans S1)))
    change ((⌈2*(R*S)⌉₊+2:ℕ):ℝ)≤_
    rw [Nat.cast_add,Nat.cast_ofNat]
    nlinarith only [a,S1]
  have charge := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right lenCap mp.le)
    (mul_nonneg (by linarith only [P0] : 0≤5*P+1) d0)
  unfold FifthSourcePositiveRows.allowance
  have eq : (len:ℝ)/m*((5*P+1)*d)=5*((len:ℝ)/m)*(P*d)+((len:ℝ)/m)*d := by ring
  have eq' : (2*R+3)*S/(m:ℝ)*((5*P+1)*d)=S/(m:ℝ)*((2*R+3)*(5*P+1)*d) := by ring
  rw [eq,eq'] at charge
  linarith only [c₁,d₁,d₂,charge]

/-- Positive content at any original cutoff satisfying the two saddle index
bounds and the explicit physical length and reference inequalities. -/
theorem capFromIndices (T ω : ℝ) (P₀ : ℕ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e ep h K X len : ℕ) (G : ℝ) (o : Mode e ep ω ω0),
    0<h → h≤N → 0<K → K≤N → 13≤X → 0<G →
    let Y := levelY ep
    let u := FixedContentBand.index ep X o.edge
    let γ := tilt ep u
    let d := ref o.ask X h
    (24/25:ℝ)*H N≤Y → Y≤workScale N → rootScale N≤10*u → u≤3*rootScale N →
    (∀p : ℕ,0<p → p≤2^e → log (p:ℝ)≤7*Y) → exp (-H N)≤d →
    log G≤2048*Y → log (K:ℝ)≤10*Y → rootScale N*Y≤2048*log (len:ℝ) →
    64≤ep ∧ AllAnglePointCount.ready o.ask T P₀ h K X len G γ ∧
    AllAnglePointCount.cap o.ask h K X G γ≤(D N)^(300000:ℝ)*d := by
  obtain ⟨J,_,numeric⟩ := across 2048 2 (by norm_num) (by norm_num)
  let F := 112*(exp 5/ω)
  filter_upwards [saddleScale 2048 T (by norm_num),numeric,integerCaps 2048 F (by norm_num),
    scaleTop.eventually_ge_atTop 1000,Dtop.eventually_ge_atTop 120,geometry,
    bandRoom 2048 (by norm_num) P₀,timeTop.eventually_ge_atTop 100]
    with N saddle data caps big D120 geo bandReq bigH
  intro e ep h K X len G o hp hN Kp KN X13 Gp Y u γ d Ylo Yhi uL uU plog dL Glog Klog long
  let a := rootScale N
  have x0 : 0<X := (by decide : 0<(13:ℕ)).trans_le X13
  have u8 : 8≤u := by linarith only [big,uL]
  have up := (by norm_num : (0:ℝ)<8).trans_le u8
  have Y1 : 1≤Y := by linarith only [Ylo,bigH]
  have Yp := zero_lt_one.trans_le Y1
  have YL : H N≤2048*levelY ep := by change H N≤2048*Y;linarith only [Ylo,Y1]
  have YU : levelY ep≤2048*ShortDescent.work N := by
    change Y≤2048*workScale N
    linarith only [Yhi,Y1]
  have uLow : a≤2048*u := by linarith only [uL,up]
  have uUp : u≤2048*a := by linarith only [uU,big]
  have prices := data ep u uLow uUp YL
  obtain ⟨wide,_,_,_,_,_,_⟩ := saddle ep u uLow uUp YL YU
  have parent (p : ℕ) (pj : p∈parents o.ask h) : AllAnglePointCount.Parameters T G γ ep X p := by
    let v := FixedContentBand.index ep X p
    have pBound : u≤v ∧ v≤2*u := by
      cases o with
      | ordinary =>
        have a : p=1 := by simpa [Mode.ask,parents] using pj
        subst p
        exact ⟨le_rfl,by change u≤2*u;linarith only [up]⟩
      | octave P w lo hi wt =>
        exact bandIndices x0 ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
          (mem_filter.mp pj).1 Y1 ((by norm_num : (1:ℝ)≤8).trans u8)
    have vL : a≤2048*v := uLow.trans (mul_le_mul_of_nonneg_left pBound.1 (by norm_num))
    have vH : v≤2048*a := by linarith only [pBound.2,uU,big]
    obtain ⟨_,old,vLow,vHigh,_,_,slope⟩ := saddle ep v vL vH YL YU
    have vp := up.trans_le pBound.1
    have vLg : TiltedPrimeBand.L v≤2*TiltedPrimeBand.L u := by
      have a := log_le_log (mul_pos (by norm_num) vp) (mul_le_mul_of_nonneg_left pBound.2 (by norm_num : (0:ℝ)≤8))
      change TiltedPrimeBand.L v≤log (8*(2*u)) at a
      rw [show 8*(2*u)=2*(8*u) by ring,log_mul (by norm_num) (mul_pos (by norm_num) up).ne'] at a
      change TiltedPrimeBand.L v≤log 2+TiltedPrimeBand.L u at a
      have c := log_le_log (by norm_num : (0:ℝ)<2) (show 2≤8*u by linarith only [u8])
      change log 2≤TiltedPrimeBand.L u at c
      linarith only [a,c]
    have shift : log G≤levelY ep*(TiltedPrimeBand.L v)^5/2 := (prices.shift G Glog).trans (by
      have c := log_le_log (mul_pos (by norm_num) up) (mul_le_mul_of_nonneg_left pBound.1 (by norm_num : (0:ℝ)≤8))
      have l0 : 0≤TiltedPrimeBand.L u := log_nonneg (by change (1:ℝ)≤8*u;linarith only [u8])
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l0 c 5) Yp.le) (by norm_num))
    have id : v*Y=log ((X:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
    change (1-SmoothRatios.saddle ep (v*Y))*Y≤_ at slope
    rw [id] at slope
    refine ⟨old,vLow,vHigh,shift,?_⟩
    change 1-SmoothRatios.saddle ep (log ((X:ℝ)/p))≤64*TiltedPrimeBand.L u/Y
    exact (le_div_iff₀ Yp).mpr (slope.trans (by linarith only [vLg]))
  have wN : workScale N≤log (N:ℝ) := by
    have eq := ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
    rw [←eq]
    exact le_mul_of_one_le_left (Yp.le.trans Yhi) (one_le_rpow geo.1 (by norm_num))
  obtain ⟨per,ybits,coef,_⟩ := caps ep u uLow prices.comparable.upper u8 Ylo Yhi
  have ready : AllAnglePointCount.ready o.ask T P₀ h K X len G γ := by
    cases o with
    | ordinary => exact parent 1 (by simp [Mode.ask,parents])
    | octave P w lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have lenp : 0<len := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero,mul_zero] at long
        exact (not_le_of_gt (mul_pos (by linarith only [big] : 0<a) Yp)) long
      have data := bandReq ep h K P len YL hp hN Kp lo lenp
        (by change _≤2048*Y;linarith only [Klog,Yp.le])
        (by change _≤2048*Y;linarith only [plog (2*P) pp hi,Yp.le]) long
      exact ⟨data.1,data.2.1,data.2.2,fun p pj => parent p pj⟩
  have hbits := per h hp hN
  have kbits := per K Kp KN
  have factor : AllAnglePointCount.factor o.ask K≤2*u^8 := by
    have u1 : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
    cases o with
    | ordinary =>
      change 1≤2*u^8
      linarith only [one_le_pow₀ (n := 8) u1]
    | octave P w lo hi wt =>
      have pp : 0<2*P := Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le lo)
      have pwork := (plog (2*P) pp hi).trans (mul_le_mul_of_nonneg_left (Yhi.trans wN) (by norm_num : (0:ℝ)≤7))
      have mult0 : 0≤CompleteBandMoment.multiplier P ω := by
        unfold CompleteBandMoment.multiplier
        exact mul_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (div_nonneg (exp_pos _).le ω0.le)
      have mult : CompleteBandMoment.multiplier P ω≤u^4 := by
        have t := mul_le_mul_of_nonneg_right pwork (mul_nonneg (by norm_num : (0:ℝ)≤16) (div_nonneg (exp_pos 5).le ω0.le))
        unfold CompleteBandMoment.multiplier
        dsimp only [F] at coef
        linarith only [t,coef]
      have go := mul_le_mul kbits mult mult0 (pow_nonneg up.le 4)
      change 1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω≤2*u^8
      nlinarith only [go,one_le_pow₀ (n := 8) u1]
  have tiltCap := prices.cap G Gp Glog
  have d0 := (exp_pos _).le.trans dL
  have u1 : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
  have hK := mul_le_mul hbits kbits (Nat.cast_nonneg K.size) (pow_nonneg up.le 4)
  have simple : (1+4*((2^ep).log2+2:ℕ):ℝ)≤5*u^4 := by linarith only [ybits,one_le_pow₀ (n := 4) u1]
  have hK' : ScalarPopulations.loss h K≤2*u^8 := by unfold ScalarPopulations.loss;nlinarith only [hK]
  have cap0 : AllAnglePointCount.cap o.ask h K X G γ≤120*u^(power 2048+20)*d := by
    have f0 : 0≤AllAnglePointCount.factor o.ask K := by
      cases o with
      | ordinary => exact zero_le_one
      | octave P w lo hi wt =>
        change 0≤1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω
        unfold CompleteBandMoment.multiplier
        exact add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
          (mul_nonneg (by norm_num) (log_natCast_nonneg _)) (div_nonneg (exp_pos _).le ω0.le)))
    have f := mul_le_mul_of_nonneg_right factor d0
    have l0 : 0≤(1+4*((2^ep).log2+2:ℕ):ℝ) := add_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    have t := mul_le_mul tiltCap simple l0 (rpow_nonneg up.le (power 2048))
    have b := mul_le_mul (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ)≤6)) f
      (mul_nonneg f0 d0) (mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg up.le (power 2048)) (mul_nonneg (by norm_num) (pow_nonneg up.le 4))))
    have c := mul_le_mul hK' b (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg Gp.le _) l0)) (mul_nonneg f0 d0))
      (mul_nonneg (by norm_num) (pow_nonneg up.le _))
    calc
      _ ≤ _ := by simpa only [AllAnglePointCount.cap,PhysicalContentSource.inflation,mul_assoc] using c
      _ = _ := by
        have eq : u^(20:ℝ)=u^(20:ℕ) := by rw [←rpow_natCast];norm_num
        rw [rpow_add up,eq]
        ring
  refine ⟨wide,ready,cap0.trans ?_⟩
  have q := rpow_le_rpow up.le prices.comparable.upper (show 0≤power 2048+20 by norm_num [power])
  have price := mul_le_mul D120 q (rpow_nonneg up.le (power 2048+20)) (zero_le_one.trans geo.1)
  have res := mul_le_mul_of_nonneg_right price d0
  apply res.trans
  rw [show D N*(D N)^(power 2048+20)=(D N)^(1+(power 2048+20)) by
    rw [rpow_add (zero_lt_one.trans_le geo.1) 1 _,rpow_one]]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le geo.1 (by norm_num [power])) d0

/-- The positive content cap on a central row at the outer main anchor. -/
theorem capAtOuter (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (T ω : ℝ) (P₀ : ℕ) (ω0 : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀(e q h b K len : ℕ) (θ t G : ℝ) (o : Mode e (next N e θ) ω ω0),
    baseBits N≤e → e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → q≤2^e →
    0<h → h≤M N*internalWidth N e → h≤N → 0<K → K≤N →
    (internalWidth N e:ℝ)/2≤b → b≤ internalWidth N e → 0≤t → t≤1 →
    0<G → log G≤2048*logCut N e θ → log (K:ℝ)≤10*logCut N e θ →
    rootScale N*logCut N e θ≤2048*log (len:ℝ) →
    let X := ⌊ShortScorePhysicalWidth.outer N q h b t⌋₊
    let u := FixedContentBand.index (next N e θ) X o.edge
    let γ := tilt (next N e θ) u
    let d := ref o.ask X h
    64≤next N e θ ∧ 13≤X ∧ exp (-H N)≤d ∧ AllAnglePointCount.ready o.ask T P₀ h K X len G γ ∧
    AllAnglePointCount.cap o.ask h K X G γ≤(D N)^(300000:ℝ)*d := by
  filter_upwards [capFromIndices T ω P₀ ω0,dividedAnchors rh 0 le_rfl,retained rh 0 le_rfl,outerRange,
    outerReference rh grh ω ω0,cutBounds,timeTop.eventually_ge_atTop 100,scaleTop.eventually_ge_atTop 1000]
    with N use anchor endpoints outer refs cuts bigH big
  intro e q h b K len θ t G o elo ehi θp θU cut qp qY hp hV hN Kp KN bL bU t0 t1 Gp Glog Klog long X u γ d
  let ep := next N e θ
  let Y := logCut N e θ
  let a := rootScale N
  let Z := ShortScorePhysicalWidth.outer N q h b t
  have ⟨Zp,_,_⟩ := outer e q h b θ t elo ehi θp θU cut qp qY hp hV bL bU t0 t1
  have low : Z/(2*(((2^ep:ℕ):ℝ)^(0:ℝ)))≤Z := by
    rw [rpow_zero,mul_one]
    exact div_le_self Zp.le (by norm_num)
  have point (k : ℕ) (kp : 0<k) (kY : k≤2^e) :=
    anchor e q h b k θ t Z elo ehi θp θU cut qp qY hp hV bL bU t0 t1 kp kY low le_rfl
  obtain ⟨_,_,uL,uU,_⟩ := point o.edge o.edgeBounds.1 o.edgeBounds.2
  have X13 := (endpoints e q h b θ t Z elo ehi θp θU cut qp qY hp hV bL bU t0 t1 low le_rfl).1
  obtain ⟨Ylo,Yhi,recur⟩ := cuts e θ θp cut ehi
  change (24/25:ℝ)*H N≤Y at Ylo
  change Y≤workScale N at Yhi
  have Y1 : 1≤Y := by linarith only [Ylo,bigH]
  have Yp := zero_lt_one.trans_le Y1
  have plog (p : ℕ) (pp : 0<p) (pY : p≤2^e) : log (p:ℝ)≤7*Y := by
    have z := log_le_log (Nat.cast_pos.mpr pp : (0:ℝ)<p) (Nat.cast_le.mpr pY)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at z
    have a := mul_le_mul_of_nonneg_right θU Yp.le
    have b₁ := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤5099/10000) (Nat.cast_nonneg (baseBits N)))
      (log_nonneg (by norm_num : (1:ℝ)≤2))
    have b₂ := mul_nonneg (mul_nonneg (by norm_num [FifthWindowCase.interior] : 0≤FifthWindowCase.interior)
      (Nat.cast_nonneg (timeBits N))) (log_nonneg (by norm_num : (1:ℝ)≤2))
    change _≤θ*Y at recur
    nlinarith only [z,a,b₁,b₂,recur,Yp.le]
  have floor := (refs e q h b θ t o elo ehi θp θU cut qp qY hp hV hN bL bU t0 t1).2.1
  have dL : exp (-H N)≤d := (exp_le_exp.mpr (by linarith only [bigH])).trans floor
  have s := use e ep h K X len G o hp hN Kp KN X13 Gp Ylo Yhi uL
    (by change u≤3*a;change u≤(289/100:ℝ)*a at uU;linarith only [uU,big]) plog dL Glog Klog long
  exact ⟨s.1,X13,dL,s.2⟩

/-- The real angular division in the central row budget uses the
original divided determinant. Bound it by the side length before
choosing the Gaussian row. -/
theorem angleBudget : ∀ᶠ N : ℕ in atTop,∀ (e q : ℕ) (θ k : ℝ),
    e≤firstBits N → 0<θ → θ≤69/20 → next N e θ≤e → 0<q → 0<k →
    k≤8*(internalWidth N e:ℝ)^2/q →
    let Y := logCut N e θ
    let G := 16*(N.size:ℝ)^11*((2^next N e θ:ℕ):ℝ)*k
    0<G ∧ log G≤2048*Y := by
  filter_upwards [geometry,cutBounds,timeTop.eventually_ge_atTop 100,
    InputDegreeScale.logTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with N geo cut big input np
  intro e q θ k hi θp θU ne qp kp cap Y G
  let V := internalWidth N e
  let c := boxBits e (baseBits N)
  have ⟨Ylo,_,recur⟩ := cut e θ θp ne hi
  change (24/25:ℝ)*H N≤Y at Ylo
  change _≤θ*Y at recur
  have Y1 : 1≤Y := by linarith only [Ylo,big]
  have Yp := zero_lt_one.trans_le Y1
  have Lp := log_pos (by norm_num : (1:ℝ)<2)
  have L1 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have F : (10000:ℝ)*c≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by
    exact_mod_cast (show 10000*c≤5001*e+5099*baseBits N+10000 by dsimp only [c,boxBits];omega)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have vr : log (V:ℝ)=(c:ℝ)*log 2 := by
    simp only [V,internalWidth,FifthHighBoxes.width,c,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have vY : log (V:ℝ)≤(69/20:ℝ)*Y+1 := by
    rw [vr]
    have pay := mul_le_mul_of_nonneg_right F Lp.le
    have θbound := mul_le_mul_of_nonneg_right θU Yp.le
    have extra : 0≤FifthWindowCase.interior*(timeBits N:ℝ)*log 2 :=
      mul_nonneg (mul_nonneg (by norm_num [FifthWindowCase.interior]) (Nat.cast_nonneg _)) Lp.le
    nlinarith only [recur,pay,θbound,extra,L1]
  have klog := log_le_log kp (cap.trans (div_le_self (mul_nonneg (by norm_num) (sq_nonneg (V:ℝ))) (Nat.one_le_cast.mpr qp)))
  rw [log_mul (by norm_num) (pow_pos Vp 2).ne',log_pow,Nat.cast_ofNat] at klog
  have R : (0:ℝ)<N.size := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have logR : log (N.size:ℝ)≤3*lam N := by
    have h : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [logSize np,input]
    have a := log_le_log R h
    rw [log_mul (by norm_num) (zero_lt_one.trans_le input).ne'] at a
    change log (N.size:ℝ)≤log 3+lam N at a
    linarith only [a,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have lamH : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans geo.2.1) (one_le_rpow geo.1 (by norm_num : (0:ℝ)≤1/3))
  have yp : 0<(((2^next N e θ:ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have r := mul_pos (by norm_num : (0:ℝ)<16) (pow_pos R 11)
  refine ⟨mul_pos (mul_pos r yp) kp,?_⟩
  dsimp only [G]
  rw [log_mul (mul_pos r yp).ne' kp.ne',log_mul r.ne' yp.ne',log_mul (by norm_num) (pow_pos R 11).ne',log_pow]
  norm_num only [Nat.cast_ofNat]
  change log 16+11*log (N.size:ℝ)+Y+log k≤2048*Y
  linarith only [klog,logR,lamH,Ylo,Y1,vY,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

end OriginalMainNearScale

#print axioms OriginalMainNearScale.rowLengths
#print axioms OriginalMainNearScale.centralPrice
#print axioms OriginalMainNearScale.capAtOuter
#print axioms OriginalMainNearScale.angleBudget
