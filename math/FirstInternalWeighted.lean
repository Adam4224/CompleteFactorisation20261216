module

public import FifthChildSchedule
public import ComparableBoxIndices
public import SignedPhysicalPlane

@[expose] public section

/-! Astra 6.2. The complete weighted parent octave on the first
internal fifth-window box. All saddle inputs refer to the actual divided
observation and are uniform over the primes of the octave. -/
noncomputable section
namespace FirstInternalWeighted

open Real Filter Finset IntegerInputScales FifthChildAlgebra FifthWindowCase PhysicalPointTest
open scoped Classical Topology BigOperators

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

private theorem logTwo : log 2≤1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private theorem workPos (N : ℕ) (d : 1≤D N) (l : 1≤lam N) : 0<W N := by
  change 0<(D N)^(1/3:ℝ)*((D N)^(1/3:ℝ)*lam N)
  positivity

/- The centre is divided by the actual prime, before the saddle is chosen. -/
theorem dividedSaddles (T : ℝ) : ∀ᶠ N : ℕ in atTop,∀x p : ℕ,0<x → 0<p →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) → p≤childY N →
    let u := FixedContentBand.index (secondBits N) x p
    let β := FixedContentBand.beta (secondBits N) x p
    let Y := secondLog N
    T≤u ∧ slopeScale N≤128*u ∧ u≤256*slopeScale N ∧ u≤Y ∧ Y≤u^4 ∧
    3/4≤β ∧ β≤1 ∧ (1-β)*Y≤32*TiltedPrimeBand.L u := by
  obtain ⟨u₀,shape⟩ := eventually_atTop.mp TiltedPhysicalBand.parameters
  let a₀ := max T (max u₀ 8)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have logSmall := Dtop.eventually (TiltedLimits.polylog 2 1 (by norm_num : (0:ℝ)<1/3))
  filter_upwards [actualRanges,geometry,logSmall,grows.eventually_ge_atTop
    (max (128*a₀) ((128:ℝ)^(4:ℕ)))] with N r geo ls big
  intro x p xp pp xl xh py u β Y
  let a := slopeScale N
  have dp := zero_lt_one.trans_le geo.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have lp := zero_lt_one.trans_le geo.2.1
  have wp := workPos N geo.1 geo.2.1
  have wp' : W N=a^2*lam N := by change a*(a*lam N)=_; ring
  have id : a*W N=log (N:ℝ) := ShortDescent.workIdentity N dp lp
  have yp : 0<Y := (div_pos wp (by norm_num)).trans_le r.nextLow
  have pLog : log (p:ℝ)≤W N := (log_le_log (Nat.cast_pos.mpr pp) (Nat.cast_le.mpr py)).trans
    (by simpa only [FifthWindowCase.childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using r.firstHigh)
  have eqY : log (((2^secondBits N:ℕ):ℝ))=Y := cutoffLog N
  have eq : u*Y=log ((x:ℝ)/p) := by
    dsimp only [u,FixedContentBand.index]
    rw [eqY,div_mul_cancel₀ _ yp.ne']
  have applied : u*Y=log (x:ℝ)-log (p:ℝ) := by
    rw [eq,log_div (Nat.cast_pos.mpr xp).ne' (Nat.cast_pos.mpr pp).ne']
  have a128 : (128:ℝ)≤a := by
    change max (128*a₀) ((128:ℝ)^(4:ℕ))≤a at big
    exact (by norm_num : (128:ℝ)≤128^(4:ℕ)).trans ((le_max_right (128*a₀) _).trans big)
  have lower : a*W N/128≤u*Y := by
    rw [←id] at xl
    linarith only [xl,applied,pLog,mul_le_mul_of_nonneg_right a128 wp.le]
  have uz : 0<u := pos_of_mul_pos_left ((div_pos (mul_pos ap wp) (by norm_num)).trans_le lower) yp.le
  have lower' : a≤128*u := by
    apply le_of_mul_le_mul_right _ wp
    linarith only [lower,mul_le_mul_of_nonneg_left r.nextHigh uz.le]
  have upper' : u≤256*a := by
    apply le_of_mul_le_mul_right _ wp
    rw [←id] at xh
    linarith only [mul_le_mul_of_nonneg_left r.nextLow uz.le,applied,xh,log_natCast_nonneg p]
  have aBig : (128:ℝ)^(4:ℕ)≤a := (le_max_right (128*a₀) _).trans big
  have LL : L N≤TiltedPrimeBand.L (D N) :=
    log_le_log (mul_pos (by norm_num) dp) (by change 2*D N≤8*D N; linarith only [dp])
  rw [pow_one] at ls
  have la : lam N≤a := geo.2.2.1.trans ((mul_le_mul_of_nonneg_left LL (by norm_num)).trans ls)
  have wLower : a^2≤W N := by
    simpa only [wp',mul_one] using (mul_le_mul_of_nonneg_left geo.2.1 (sq_nonneg a))
  have wUpper : W N≤a^3 := by rw [wp']; nlinarith only [mul_le_mul_of_nonneg_left la (sq_nonneg a)]
  have uY : u≤Y := by
    have two := mul_le_mul_of_nonneg_right
      ((by norm_num : (16384:ℝ)≤128^(4:ℕ)).trans aBig) ap.le
    have ny := r.nextLow
    change W N/64≤Y at ny
    nlinarith only [upper',wLower,two,ny]
  have Yu : Y≤u^4 := by
    have ab := mul_le_mul_of_nonneg_right aBig (pow_nonneg ap.le 3)
    have up := pow_le_pow_left₀ ap.le lower' 4
    have ny := r.nextHigh
    change Y≤W N at ny
    nlinarith only [ny,wUpper,ab,up]
  have base : a₀≤u := by
    change max (128*a₀) ((128:ℝ)^(4:ℕ))≤a at big
    linarith only [(le_max_left (128*a₀) ((128:ℝ)^(4:ℕ))).trans big,lower']
  obtain ⟨u2,_,slow⟩ := shape u ((le_max_left u₀ 8).trans ((le_max_right T _).trans base))
  obtain ⟨bL,bU,pressure⟩ := TiltedPhysicalPrefix.saddleAt (secondBits N) r.bits u2 slow (eqY.symm ▸ uY)
  change 3/4≤SmoothRatios.saddle (secondBits N) (u*log (cutoff N:ℝ)) at bL
  change SmoothRatios.saddle (secondBits N) (u*log (cutoff N:ℝ))≤1 at bU
  change DyadicSaddle.pressure (cutoff N) (SmoothRatios.saddle (secondBits N)
    (u*log (cutoff N:ℝ)))=u*log (cutoff N:ℝ) at pressure
  rw [cutoffLog N,eq] at bL bU
  rw [cutoffLog N,eq] at pressure
  have press : DyadicSaddle.pressure (cutoff N) β=u*log (cutoff N:ℝ) := by
    rw [cutoffLog N,eq]; exact pressure
  have steep := (DyadicSaddle.steep (secondBits N) r.bits u β u2
    (by change 1/2≤SmoothRatios.saddle (secondBits N) (log ((x:ℝ)/p)); linarith only [bL]) bU press).1
  rw [eqY] at steep
  exact ⟨(le_max_left _ _).trans base,lower',upper',uY,Yu,bL,bU,steep⟩

/-- All the logarithmic width and progression cutoff estimates for a
retained marked-child cell. The octave is selected before the coefficients. -/
theorem geometryPrices (C : ℝ) (C0 : 0≤C) (P₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ {k h : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (K P : ℕ), 0<K → K∣k → cutoff N≤P → 2*P≤childY N →
    let x := f.x
    let len := w.len
    let Y := secondLog N
    let G : ℝ := 2*x*cutoff N*K/len
    0<x ∧ 0<len ∧ h≤N ∧
    log (N:ℝ)/64≤log (x:ℝ) ∧ log (x:ℝ)≤4*log (N:ℝ) ∧
    exp (-(ShortDescent.meshCost N))/4≤(len:ℝ)/x ∧
    (len:ℝ)/x≤2*exp (-(ShortDescent.meshCost N)) ∧
    4*(len:ℝ)≤x ∧
    log ((len:ℝ)/w.period)≥(13/16:ℝ)*log (x:ℝ) ∧
    log (w.period:ℝ)≤(1/8:ℝ)*log (x:ℝ) ∧
    (15/16:ℝ)*log (x:ℝ)≤log (len:ℝ) ∧
    P₀≤P ∧ log (h:ℝ)≤(P:ℝ)/8 ∧ 2*(K*(2*P))≤len ∧
    0<G ∧ log G≤26*Y := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have logPos := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [retainedCell C 1 C0 (by norm_num),actualRanges,geometry,
    logMeshBound,childDeterminantSize,grows.eventually_ge_atTop 100000,
    logPos.eventually_ge_atTop 1000,grows.eventually_ge_atTop (P₀:ℝ)]
    with N cells ranges geo mesh det big logN priceP
  intro k h w f K P Kp Kk yP Py x len Y G
  change 100000≤slopeScale N at big
  change 1000≤log (N:ℝ) at logN
  obtain ⟨xp,lp,hn,xl,xh,rl,ru,mx,lx,_,_,_,_⟩ := cells f.q h f.b k f.t f.l f.step
    f.qp f.hp f.kp f.qY f.strip f.box f.slope0 f.slope1 f.height f.det f.lo f.hi f.stepMin f.stepMax
  change 0<x at xp
  change 0<ShortScorePhysicalWidth.integerLength f.l f.step at lp
  rw [←f.len] at lp rl ru lx
  change log (N:ℝ)/64≤log (x:ℝ) at xl
  change ((h*k:ℕ):ℝ)≤(x:ℝ)^(1/8:ℝ) at mx
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lp
  have mr : 0<(w.period:ℝ) := Nat.cast_pos.mpr w.pp
  have dp := zero_lt_one.trans_le geo.1
  have ap : 0<slopeScale N := rpow_pos_of_pos dp _
  have wp := workPos N geo.1 geo.2.1
  have id : slopeScale N*W N=log (N:ℝ) :=
    ShortDescent.workIdentity N dp (zero_lt_one.trans_le geo.2.1)
  have wform : W N=(slopeScale N)^2*lam N := by change slopeScale N*(slopeScale N*lam N)=_;ring
  have yL := ranges.nextLow
  change W N/64≤Y at yL
  have yp : 0<Y := (div_pos wp (by norm_num)).trans_le yL
  have aY : 2*slopeScale N≤Y := by
    have lower := mul_le_mul_of_nonneg_right big ap.le
    have wind := mul_le_mul_of_nonneg_left geo.2.1 (sq_nonneg (slopeScale N))
    rw [mul_one,←wform] at wind
    nlinarith only [lower,wind,yL]
  have yLog : log (cutoff N:ℝ)=Y := cutoffLog N
  have yr : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pp : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP
  have p2r : 0<((2*P:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) pp)
  have logp : log ((2*P:ℕ):ℝ)≤W N := (log_le_log p2r (Nat.cast_le.mpr Py)).trans
    (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ranges.firstHigh)
  have prmax : (P:ℝ)≥exp Y := by
    rw [←yLog,exp_log yr];exact Nat.cast_le.mpr yP
  have logNf : 8*log (N:ℝ)≤(P:ℝ) := by
    apply le_trans _ prmax
    apply (log_le_iff_le_exp (by linarith only [logN] : (0:ℝ)<8*log (N:ℝ))).mp
    rw [log_mul (by norm_num) (by linarith only [logN] : log (N:ℝ)≠0)]
    change log (8:ℝ)+lam N≤Y
    have heavy := mul_le_mul_of_nonneg_right
      (show (16384:ℝ)≤(slopeScale N)^2 by nlinarith only [big])
      (zero_le_one.trans geo.2.1)
    rw [←wform] at heavy
    linarith only [heavy,yL,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have pLarge : P₀≤P := by
    change (P₀:ℝ)≤slopeScale N at priceP
    have ex := log_le_sub_one_of_pos (exp_pos Y)
    rw [log_exp] at ex
    have e : (P₀:ℝ)≤exp Y := by linarith only [priceP,aY,ap,ex]
    exact_mod_cast e.trans prmax
  have hLog := (log_le_log (Nat.cast_pos.mpr f.hp) (Nat.cast_le.mpr hn)).trans (show _≤(P:ℝ)/8 by linarith only [logNf])
  have Klimit : K≤2*(childV N)^2 := (Nat.le_of_dvd f.kp Kk).trans
    ((Nat.le_mul_of_pos_left k f.qp).trans f.det)
  have kLog := (det K Kp Klimit).1
  have lLog := log_le_log (rpow_pos_of_pos xr (15/16:ℝ)) lx
  rw [log_rpow xr] at lLog
  have mLog := log_le_log mr (show (w.period:ℝ)≤(x:ℝ)^(1/8:ℝ) by rwa [f.period])
  rw [log_rpow xr] at mLog
  have quotient : (13/16:ℝ)*log (x:ℝ)≤log ((len:ℝ)/w.period) := by
    rw [log_div lr.ne' mr.ne']; linarith only [lLog,mLog]
  have kSpace : 2*(K*(2*P))≤len := by
    have kk : 0<(K:ℝ) := Nat.cast_pos.mpr Kp
    have term : 0<2*(K:ℝ)*((2*P:ℕ):ℝ) := mul_pos (mul_pos (by norm_num) kk) p2r
    have ll : 2*(K:ℝ)*((2*P:ℕ):ℝ)≤len := (log_le_log_iff term lr).mp (by
      rw [log_mul (mul_pos (by norm_num) kk).ne' p2r.ne',log_mul (by norm_num) kk.ne']
      have m := mul_le_mul_of_nonneg_right big wp.le
      rw [id] at m
      change log (len:ℝ)≥(15/16:ℝ)*log (x:ℝ) at lLog
      change log (K:ℝ)≤22*Y at kLog
      have yHigh : Y≤W N := ranges.nextHigh
      linarith only [logTwo,kLog,logp,lLog,xl,m,yHigh,yp.le,logN])
    have ll' : 2*K*(2*P)≤len := by exact_mod_cast ll
    exact (mul_assoc 2 K (2*P)) ▸ ll'
  have lη := log_le_log (div_pos (exp_pos _) (by norm_num)) rl
  change log (exp (-(ShortDescent.meshCost N))/4)≤log ((len:ℝ)/x) at lη
  rw [log_div (exp_ne_zero _) (by norm_num),log_exp,log_div lr.ne' xr.ne'] at lη
  have kr : 0<(K:ℝ) := Nat.cast_pos.mpr Kp
  have gPos : 0<G := div_pos (mul_pos (mul_pos (mul_pos (by norm_num) xr) yr) kr) lr
  change log (K:ℝ)≤22*Y at kLog
  have glog : log G≤26*Y := by
    dsimp only [G]
    have two : 0<(2:ℝ)*(x:ℝ) := mul_pos (by norm_num) xr
    have three := mul_pos two yr
    rw [log_div (mul_pos three kr).ne' lr.ne',log_mul three.ne' kr.ne',
      log_mul two.ne' yr.ne',log_mul (by norm_num) xr.ne',yLog]
    linarith only [logTwo,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),aY,big,mesh.2,kLog,lη]
  have η : exp (-(ShortDescent.meshCost N))≤1/8 := by
    have price : log (8:ℝ)≤ShortDescent.meshCost N := by
      have gain : 1≤ShortDescent.rate N := one_le_rpow geo.1 (by norm_num [ShortDescent.rate])
      have deg : 3≤mainDegree N := (ActualFieldDegree.rounding _).2.1
      have d : (3:ℝ)≤mainDegree N := Nat.cast_le.mpr deg
      have c := log_nonneg (show (1:ℝ)≤100*(mainDegree N:ℝ) by linarith only [d])
      have t : 0≤2*(D N)^(1/6:ℝ)*(lam N)^2 := by positivity
      unfold ShortDescent.meshCost
      linarith only [gain,c,t,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    calc
      exp (-(ShortDescent.meshCost N))≤exp (-log 8) := exp_le_exp.mpr (neg_le_neg price)
      _=1/8 := by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<8),one_div]
  have fits : 4*(len:ℝ)≤x := by
    have b := (div_le_iff₀ xr).mp (show (len:ℝ)/x≤2*exp (-(ShortDescent.meshCost N)) from ru)
    nlinarith only [b,mul_le_mul_of_nonneg_right η xr.le]
  exact ⟨xp,lp,hn,xl,xh,rl,ru,fits,quotient,mLog,lLog,pLarge,hLog,kSpace,gPos,glog⟩

theorem bandScales (T : ℝ) :
    ∀ᶠ N : ℕ in atTop,∀x P : ℕ,0<x → cutoff N≤P → 2*P≤childY N →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let e := secondBits N
    let Y := secondLog N
    let u := FixedContentBand.index e x (2*P)
    let γ := 64*TiltedPrimeBand.L u/Y
    T≤u ∧ 8≤u ∧ slopeScale N≤128*u ∧ u≤256*slopeScale N ∧
    0<Y ∧ 0≤γ ∧
    (∀p∈CompleteBandMoment.band P, let v := FixedContentBand.index e x p
      let β := FixedContentBand.beta e x p
      u≤v ∧ v≤2*u ∧ T≤v ∧ v≤Y ∧ Y≤v^4 ∧ 3/4≤β ∧ β≤1 ∧ 1-β≤γ) ∧
    (∀G : ℝ,0<G → log G≤26*Y → G^γ≤u^(3328:ℝ)) := by
  filter_upwards [dividedSaddles (max T 8)] with N s
  intro x P xp yP Py xl xh e Y u γ
  have Pp : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP
  have p2 : 0<2*P := Nat.mul_pos (by decide) Pp
  have s₂ := s x (2*P) xp p2 xl xh Py
  rcases s₂ with ⟨small,aU,uA,uY,_,_,_,_⟩
  change max T 8≤u at small
  change u≤Y at uY
  have u8 := (le_max_right T (8:ℝ)).trans small
  have up : 0<u := by linarith only [u8]
  have yp := up.trans_le uY
  have Lu : 0≤TiltedPrimeBand.L u := log_nonneg (by linarith only [u8] : (1:ℝ)≤8*u)
  have γz : 0≤γ := div_nonneg (mul_nonneg (by norm_num) Lu) yp.le
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have ylog : log (((2^e:ℕ):ℝ))=Y := cutoffLog N
  have y1 : 1≤Y := by linarith only [u8,uY]
  have ueq : u*Y=log ((x:ℝ)/((2*P:ℕ):ℝ)) := by
    dsimp only [u,FixedContentBand.index]; rw [ylog,div_mul_cancel₀ _ yp.ne']
  have γeq : γ*Y=64*TiltedPrimeBand.L u := div_mul_cancel₀ _ yp.ne'
  refine ⟨(le_max_left T 8).trans small,u8,aU,uA,yp,γz,?_,?_⟩
  · intro p pj v β
    obtain ⟨Plo,phi⟩ := mem_Ioc.mp (mem_filter.mp pj).1
    have php := Pp.trans Plo
    have pr : 0<(p:ℝ) := Nat.cast_pos.mpr php
    have p2r : 0<((2*P:ℕ):ℝ) := Nat.cast_pos.mpr p2
    obtain ⟨vT,_,_,vY,Yv,bmin,bmax,steep⟩ := s x p xp php xl xh (phi.trans Py)
    have veq : v*Y=log ((x:ℝ)/p) := by
      dsimp only [v,FixedContentBand.index]; rw [ylog,div_mul_cancel₀ _ yp.ne']
    rw [log_div xr.ne' p2r.ne'] at ueq
    rw [log_div xr.ne' pr.ne'] at veq
    have logs := log_le_log pr (Nat.cast_le.mpr phi)
    have uv : u≤v := le_of_mul_le_mul_right (by linarith only [logs,ueq,veq]) yp
    have logs' := log_le_log p2r (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 Plo.le : 2*P≤2*p))
    push_cast at logs'
    change log (2*(P:ℝ))≤log (2*(p:ℝ)) at logs'
    rw [log_mul (by norm_num) pr.ne'] at logs'
    have two : v≤2*u := by
      apply le_of_mul_le_mul_right _ yp
      have full : 1≤u*Y := one_le_mul_of_one_le_of_one_le (by linarith only [u8]) y1
      push_cast at ueq
      linarith only [veq,ueq,logs',full,logTwo,mul_assoc (2:ℝ) u Y]
    have Lv : TiltedPrimeBand.L v≤2*TiltedPrimeBand.L u := by
      have vz := up.trans_le uv
      have b := log_le_log (mul_pos (by norm_num) vz)
        (mul_le_mul_of_nonneg_left two (by norm_num : (0:ℝ)≤8))
      change log (8*v)≤log (8*(2*u)) at b
      rw [show 8*(2*u)=2*(8*u) by ring,log_mul (by norm_num) (mul_pos (by norm_num) up).ne'] at b
      have big := log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [u8] : 2≤8*u)
      change log 2≤TiltedPrimeBand.L u at big
      change TiltedPrimeBand.L v≤log 2+TiltedPrimeBand.L u at b
      linarith only [b,big]
    have more : 1-β≤γ := by
      apply le_of_mul_le_mul_right _ yp
      change (1-β)*Y≤32*TiltedPrimeBand.L v at steep
      linarith only [γeq,steep,Lv]
    exact ⟨uv,two,(le_max_left T 8).trans vT,vY,Yv,bmin,bmax,more⟩
  · intro G gp lg
    have upper := mul_le_mul_of_nonneg_right lg γz
    have eq : (26*Y)*γ=1664*TiltedPrimeBand.L u := by linarith only [γeq,mul_comm Y γ,mul_assoc (26:ℝ) Y γ]
    have tiny := log_le_log (by norm_num : (0:ℝ)<8) u8
    have logu : TiltedPrimeBand.L u≤2*log u := by
      change log (8*u)≤2*log u
      rw [log_mul (by norm_num) up.ne']
      linarith only [tiny]
    rw [rpow_def_of_pos gp,rpow_def_of_pos up,exp_le_exp]
    linarith only [upper,eq,logu]

theorem actualFullContent (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {k h : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (K P : ℕ) (ω : ℝ) (weight : ℕ→ℝ)
      (yP : cutoff N≤P) (ωpos : 0<ω)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    0<K → K∣k → h.Coprime K → 2*P≤childY N →
    let e := secondBits N
    let o : Request e := .band P ω weight yP ωpos wt
    let G : ℝ := 2*f.x*cutoff N*K/w.len
    let u := FixedContentBand.index e f.x (2*P)
    let γ := 64*TiltedPrimeBand.L u/secondLog N
    (∀t, ContentProjection.mean (ContentProjection.cell f.x w.len h) (fun n => n.gcd K)
      (test o).read t≤AllAnglePointCount.cap o h K f.x G γ) ∧ G^γ≤u^(3328:ℝ) := by
  obtain ⟨T,P₀,bounded⟩ := AllAnglePointCount.bounded rh grh
  filter_upwards [geometryPrices C C0 P₀,bandScales (max T (exp 81)),actualRanges] with N geo saddle sched
  intro k h w f K P ω weight yP ωpos wt Kp Kk cop Py e o G u γ
  obtain ⟨xp,_,_,xl,xh,_,_,fits,_,_,_,pLarge,hLog,kLen,Gp,gLog⟩ := geo f K P Kp Kk yP Py
  obtain ⟨_,_,_,_,Yp,_,parents,price⟩ := saddle f.x P xp yP Py xl xh
  have ready : AllAnglePointCount.ready o T P₀ h K f.x w.len G γ := by
    refine ⟨pLarge,hLog,kLen,?_⟩
    intro p pj
    have hp := (mem_filter.mp pj).1
    obtain ⟨_,_,T₀,lo,hi,_,_,tilt⟩ := parents p hp
    have vLog : 80≤TiltedPrimeBand.L (FixedContentBand.index e f.x p) := by
      have floor := (le_max_right T (exp 81)).trans T₀
      have big := floor.trans (le_mul_of_one_le_left ((exp_pos 81).trans_le floor).le
        (by norm_num : (1:ℝ)≤8))
      have lb := log_le_log (exp_pos 81) big
      rw [log_exp] at lb
      exact (by norm_num : (80:ℝ)≤81).trans lb
    have L5 := vLog.trans (le_self_pow₀ (by linarith only [vLog] :
      1≤TiltedPrimeBand.L (FixedContentBand.index e f.x p)) (by decide : 5≠0))
    have shift : log G≤log (((2^e:ℕ):ℝ))*(TiltedPrimeBand.L (FixedContentBand.index e f.x p))^5/2 := by
      change log G≤log (cutoff N:ℝ)*_/2
      rw [cutoffLog N]
      have b := mul_le_mul_of_nonneg_left L5 Yp.le
      change log G≤26*secondLog N at gLog
      linarith only [b,gLog,Yp.le]
    have ylog : log (((2^e:ℕ):ℝ))=secondLog N := cutoffLog N
    exact ⟨(le_max_left T (exp 81)).trans T₀,ylog.symm ▸ lo,ylog.symm ▸ hi,shift,tilt⟩
  have wide : 2*(h*K)≤w.len := (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left h (Nat.le_of_dvd f.kp Kk))).trans (f.period ▸ w.wide)
  exact ⟨bounded e f.x w.len h K f.x o G γ sched.bits f.hp Kp cop wide xp fits le_rfl ready,
    price G Gp gLog⟩

/-- The first internal height has enough reserve to normalize an
omitted whole-mesh term by both weighted densities. -/
theorem sharpDensityFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x : ℕ,0<x →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    exp (-(1536*H N))≤SmoothRatios.Ψ (cutoff N) x/x := by
  obtain ⟨u₀,law⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have room := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [saddleIndex,actualRanges,geometry,grows.eventually_ge_atTop (4096*(max u₀ 2)),
    room,Ltop.eventually_ge_atTop 530] with N ix schedule g large sep ll
  intro x xp xl xh
  let y := cutoff N
  let u := FifthChildAlgebra.index N x
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  change u≤256*slopeScale N at high
  change 4096*(max u₀ 2)≤slopeScale N at large
  have u2 : 2≤u := by linarith only [large,low,le_max_right u₀ 2]
  have up : 0<u := by linarith only [u2]
  have yl : log (y:ℝ)=secondLog N := cutoffLog N
  have raw := law u (by linarith only [large,low,le_max_left u₀ 2]) (secondBits N) schedule.bits
    (yl ▸ uy) (yl ▸ yu)
  change |log (SmoothRatios.Ψ y (exp (u*log (y:ℝ)))/exp (u*log (y:ℝ)))+u*log u|≤_ at raw
  rw [yl,eq,exp_log (Nat.cast_pos.mpr xp : 0<(x:ℝ))] at raw
  rw [rpow_one] at sep
  change 4096*slopeScale N≤D N at sep
  have l := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) up)
    (show 8*u≤2*D N by linarith only [high,sep,up])
  have L0 : 0≤L N := by linarith only [ll]
  have lu : log u≤L N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have ull : log (TiltedPrimeBand.L u)≤L N := by
    have uL : TiltedPrimeBand.L u≤L N := l
    have pos : 0<TiltedPrimeBand.L u := log_pos (by linarith only [u2] : (1:ℝ)<8*u)
    linarith only [log_le_sub_one_of_pos pos,uL]
  have cost := mul_le_mul_of_nonneg_left (show 530+log (TiltedPrimeBand.L u)+log u≤3*L N by
    linarith only [ll,ull,lu]) up.le
  have work := mul_le_mul high g.2.2.2.1 L0
    (mul_nonneg (by norm_num : (0:ℝ)≤256) (rpow_nonneg (zero_le_one.trans g.1) _))
  change u*L N≤256*slopeScale N*(2*lam N) at work
  have identity : slopeScale N*lam N=H N := rfl
  have floor : -(1536*H N)≤log (SmoothRatios.Ψ y x/x) := by
    nlinarith only [(abs_le.mp raw).1,cost,work,identity]
  exact (exp_le_exp.mpr floor).trans (exp_log (div_pos
    (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp))).le

/-- A parent in the original long band uses the density at the real
quotient. Both integer floors are accounted for before invoking RH. -/
theorem dividedDensity (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {k h : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (p : ℕ),0<p → p≤childY N →
    exp (-(1536*H N))/2≤FixedContentBand.dens (secondBits N) f.x p := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [retainedEndpoint C C0,sharpDensityFloor rh,actualRanges,geometry,
    grows.eventually_ge_atTop 192] with N ep density ranges g big
  intro k h w f p pp py
  obtain ⟨_,_,ll,fx,_,xU⟩ := ep f.q h f.b f.t f.l f.qp f.hp f.qY f.strip f.box f.slope0
    f.slope1 f.height f.lo f.hi
  let x : ℕ := f.x
  let v : ℝ := (x:ℝ)/p
  let s : ℕ := ⌊v⌋₊
  have xp : 0<x := (by decide : 0<13).trans_le fx
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  have vp : 0<v := div_pos xr pr
  have wp := workPos N g.1 g.2.1
  have id : slopeScale N*W N=log (N:ℝ) :=
    ShortDescent.workIdentity N (zero_lt_one.trans_le g.1) (zero_lt_one.trans_le g.2.1)
  have pos : 0<log (N:ℝ) := by rw [←id]; exact mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le g.1) _) wp
  have budget := mul_le_mul_of_nonneg_right (show 192≤slopeScale N from big) wp.le
  rw [id] at budget
  have pLog : log (p:ℝ)≤W N := (log_le_log pr (Nat.cast_le.mpr py)).trans
    (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ranges.firstHigh)
  have lpos : 0<f.l := by
    by_contra! z
    rw [Nat.floor_of_nonpos z] at fx
    omega
  have l2 : 2≤f.l := (log_le_log_iff (by norm_num) lpos).mp (by linarith only [logTwo,ll,pos])
  have fHalf : f.l/2≤(x:ℝ) := by
    have t := Nat.lt_floor_add_one f.l
    change f.l<(x:ℝ)+1 at t
    linarith only [t,l2]
  have base := log_le_log (half_pos lpos) fHalf
  rw [log_div lpos.ne' (by norm_num)] at base
  have vLog : log v=log (x:ℝ)-log (p:ℝ) := log_div xr.ne' pr.ne'
  have v2 : 2≤v := (log_le_log_iff (by norm_num) vp).mp (by
    linarith only [ll,base,vLog,logTwo,pLog,budget,pos])
  have half : v/2≤(s:ℝ) := by
    have t := Nat.lt_floor_add_one v
    change v<(s:ℝ)+1 at t
    linarith only [v2,t]
  have sr := (half_pos vp).trans_le half
  have sLog := log_le_log (half_pos vp) half
  rw [log_div vp.ne' (by norm_num)] at sLog
  have sL : log (N:ℝ)/64≤log (s:ℝ) := by
    linarith only [ll,base,vLog,sLog,logTwo,pLog,budget]
  have sLe : (s:ℝ)≤v := Nat.floor_le vp.le
  have su := log_le_log sr sLe
  have sU : log (s:ℝ)≤4*log (N:ℝ) := by
    change log (x:ℝ)≤4*log (N:ℝ) at xU
    linarith only [su,xU,vLog,log_natCast_nonneg p]
  have use := density s (Nat.cast_pos.mp sr) sL sU
  have cast : SmoothRatios.Ψ (cutoff N) s=SmoothRatios.Ψ (cutoff N) v := by
    simp [SmoothRatios.Ψ,s]
  rw [cast] at use
  have gain := mul_le_mul_of_nonneg_left half (exp_pos (-(1536*H N))).le
  change exp (-(1536*H N))/2≤SmoothRatios.Ψ (cutoff N) v/v
  exact (le_div_iff₀ vp).mpr (by linarith only [gain,(le_div_iff₀ sr).mp use])

theorem bandDensity (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ {k h : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P : ℕ) (weight : ℕ→ℝ)
      (yP : cutoff N≤P) (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    2*P≤childY N →
    exp (-(1537*H N))≤ref (.band P ω weight yP ωpos wt : Request (secondBits N)) f.x h := by
  obtain ⟨P₀,count⟩ := eventually_atTop.mp (PhysicalParentBand.population rh grh)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometryPrices C C0 P₀,dividedDensity rh C C0,actualRanges,geometry,
    grows.eventually_ge_atTop (max 2 (log (32/ω)+2))] with N geo density ranges g big
  intro k h w f P weight yP wt Py
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,pl,hTiny,_,_,_⟩ := geo f k P f.kp (dvd_refl _) yP Py
  let J := CompleteBandMoment.allowed P h
  let Q := log ((2*P:ℕ):ℝ)
  let T := exp (-(1536*H N))
  have Pp : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP
  have Pr : 0<(P:ℝ) := Nat.cast_pos.mpr Pp
  have Qp : 0<Q := log_pos (Nat.one_lt_cast.mpr (by omega : 1<2*P))
  have members (p) (pj : p∈J) : p.Prime ∧ p≤2*P :=
    ⟨(mem_filter.mp (mem_filter.mp pj).1).2,(mem_Ioc.mp (mem_filter.mp (mem_filter.mp pj).1).1).2⟩
  have cnt := count P pl h f.hp hTiny
  rw [←CompleteBandMoment.allowedEq] at cnt
  change (P:ℝ)/(8*Q)≤(J.card:ℝ) at cnt
  have low (p) (pj : p∈J) :
      ω*T/(4*(P:ℝ))≤weight p*FixedContentBand.dens (secondBits N) f.x p/(p:ℝ) := by
    have pr : 0<(p:ℝ) := Nat.cast_pos.mpr (members p pj).1.pos
    have d := density f p (members p pj).1.pos ((members p pj).2.trans Py)
    have lower := mul_le_mul (wt p (mem_filter.mp pj).1).1 d
      (div_nonneg (exp_pos _).le (by norm_num)) (ωpos.le.trans (wt p (mem_filter.mp pj).1).1)
    change ω*(T/2)≤_ at lower
    calc
      _ = (ω*(T/2))/(2*(P:ℝ)) := by ring
      _ ≤ (ω*(T/2))/(p:ℝ) := div_le_div_of_nonneg_left
        (mul_nonneg ωpos.le (div_nonneg (exp_pos _).le (by norm_num))) pr
        (by exact_mod_cast (members p pj).2)
      _ ≤ _ := div_le_div_of_nonneg_right lower pr.le
  have all := sum_le_sum low
  rw [sum_const,nsmul_eq_mul] at all
  have refBound : ω*T/(32*Q)≤ref (.band P ω weight yP ωpos wt : Request (secondBits N)) f.x h := by
    have nz : 0≤ω*T/(4*(P:ℝ)) :=
      div_nonneg (mul_nonneg ωpos.le (exp_pos _).le) (mul_nonneg (by norm_num) Pr.le)
    have paid := mul_le_mul_of_nonneg_right cnt nz
    change _≤∑ p∈J,weight p*FixedContentBand.dens (secondBits N) f.x p/(p:ℝ)
    have eq : (P:ℝ)/(8*Q)*(ω*T/(4*(P:ℝ)))=ω*T/(32*Q) := by
      field_simp [Pr.ne',Qp.ne']
      ring
    rw [←eq]
    exact paid.trans all
  have QW : Q≤W N :=
    (log_le_log (Nat.cast_pos.mpr (Nat.mul_pos (by decide) Pp)) (Nat.cast_le.mpr Py)).trans
      (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ranges.firstHigh)
  have wp := workPos N g.1 g.2.1
  change max 2 (log (32/ω)+2)≤slopeScale N at big
  have id : slopeScale N*W N=log (N:ℝ) :=
    ShortDescent.workIdentity N (zero_lt_one.trans_le g.1) (zero_lt_one.trans_le g.2.1)
  have one : 1≤slopeScale N := (by norm_num : (1:ℝ)≤2).trans ((le_max_left _ _).trans big)
  have wLog : log (W N)≤lam N := log_le_log wp
    (id ▸ le_mul_of_one_le_left wp.le one)
  have expPrice : 32*Q/ω≤exp (H N) := by
    apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left QW (by norm_num)) ωpos.le)
    have fp := div_pos (by norm_num : (0:ℝ)<32) ωpos
    rw [show (32:ℝ)*W N/ω=(32/ω)*W N by ring]
    apply (log_le_iff_le_exp (mul_pos fp wp)).mp
    rw [log_mul fp.ne' wp.ne']
    have HB := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans big) (zero_le_one.trans g.2.1)
    have Hp : 0≤(slopeScale N-1)*(lam N-1) := mul_nonneg (sub_nonneg.mpr one) (sub_nonneg.mpr g.2.1)
    change _≤slopeScale N*lam N at HB ⊢
    nlinarith only [HB,Hp,wLog,g.2.1,one,(le_max_right 2 (log (32/ω)+2)).trans big]
  have den : 0<32*Q := mul_pos (by norm_num) Qp
  have final : exp (-(1537*H N))≤ω*T/(32*Q) := by
    apply (le_div_iff₀ den).mpr
    have pay := mul_le_mul_of_nonneg_right ((div_le_iff₀ ωpos).mp expPrice) (exp_pos (-(1537*H N))).le
    have E : exp (H N)*exp (-(1537*H N))=T := by
      rw [←exp_add]; congr 1; ring
    calc
      _=32*Q*exp (-(1537*H N)) := by ring
      _≤_ := pay
      _=ω*T := by rw [mul_comm (exp (H N)) ω,mul_assoc,E]
  exact final.trans refBound

def localScore (u : ℝ) := RoundedScoreCutoffs.up (10*log u)

private theorem log2Power (e : ℕ) : Nat.log2 (2^e)=e := by
  rw [Nat.log2_eq_log_two, Nat.log_pow (by decide : 1 < 2)]

structure IntegerPrices (N : ℕ) (u J ρ F : ℝ) : Prop where
  logCutoff : 16*H N≤secondLog N*L N
  widths : secondLog N*(L N)^24+H N*(L N)^8≤(13/1024:ℝ)*log (N:ℝ)
  inside : IntegerPhaseDenominator.z N≤cutoff N
  bits : ∀j : ℕ,0<j → j≤N → (j.size:ℝ)≤u^4
  ybits : (((cutoff N).log2+2:ℕ):ℝ)≤u^4
  bandPrice : F*W N≤u^4
  meshRoom : log ((IntegerPhaseDenominator.U N ρ*
    max (IntegerPhaseDenominator.z N^IntegerPhaseDenominator.ν N) (cutoff N):ℕ):ℝ)≤2*secondLog N
  localCut : 0<localScore u ∧ localScore u≤cutoff N ∧ u^10≤(localScore u:ℝ) ∧
    log (localScore u:ℝ)≤21*TiltedPrimeBand.L u
  scalarTilt : 64*TiltedPrimeBand.L u/secondLog N≤1/u
  scoreTilt : 64*TiltedPrimeBand.L u/secondLog N≤ScaleUnitSieve.tau (IntegerPhaseDenominator.z N)
  spectral : ρ*H N+IntegerPhaseDenominator.r N ρ≤log (N:ℝ)/2048

theorem integerPrices (J ρ F : ℝ) (J0 : 0≤J) (ρ0 : 0≤ρ) (F0 : 0≤F) :
    ∀ᶠ N : ℕ in atTop,∀u : ℝ,8≤u → slopeScale N≤128*u → u≤256*slopeScale N →
    ComparableBoxIndices.Ranges N u 1 ρ J → IntegerPrices N u J ρ F := by
  let E : ℝ := 2^40*(1+J+ρ+F)
  have E0 : 0≤E := by dsimp only [E]; positivity
  filter_upwards [ShortDescent.logarithmBudget E E0 24 (by norm_num : (0:ℝ)<1/3),
    geometry,IntegerInputScales.schedule ρ,actualRanges] with N huge g sched rs
  intro u u8 uL uH aR
  let a := slopeScale N
  let l := L N
  let Y := secondLog N
  let z := IntegerPhaseDenominator.z N
  let U := IntegerPhaseDenominator.U N ρ
  let Lu := TiltedPrimeBand.L u
  have l1 : 1≤l := by linarith only [sched.2.1]
  have l0 := zero_le_one.trans l1
  have u1 : 1≤u := (by norm_num : (1:ℝ)≤8).trans u8
  have up := zero_lt_one.trans_le u1
  have a1 : 1≤a := one_le_rpow g.1 (by norm_num)
  have a0 := zero_le_one.trans a1
  have wp := workPos N g.1 g.2.1
  have dp := zero_lt_one.trans_le g.1
  have id : a*W N=log (N:ℝ) := ShortDescent.workIdentity N dp (zero_lt_one.trans_le g.2.1)
  have hEq : H N=a*lam N := rfl
  have wEq : W N=a^2*lam N := by change a*(a*lam N)=_;ring
  have nEq : log (N:ℝ)=a^3*lam N := by rw [←id,wEq];ring
  have a2 : a^2≤W N := by rw [wEq];exact le_mul_of_one_le_right (sq_nonneg a) g.2.1
  have wy : W N/64≤Y := rs.nextLow
  have yW : Y≤W N := rs.nextHigh
  have yp := (div_pos wp (by norm_num : (0:ℝ)<64)).trans_le wy
  have Hl : 0≤H N := by rw [hEq]; exact mul_nonneg a0 (zero_le_one.trans g.2.1)
  have Wl : H N≤W N := le_mul_of_one_le_left Hl a1
  have nW : W N≤log (N:ℝ) := id ▸ le_mul_of_one_le_left wp.le a1
  have n1 : 1≤log (N:ℝ) := (one_le_pow₀ (n := 2) a1).trans (a2.trans nW)
  have lo (i : ℕ) (i24 : i≤24) : E*l^i≤a := by
    have fit := pow_le_pow_right₀ l1 i24
    exact (mul_le_mul_of_nonneg_left fit E0).trans huge
  have Ebig : (2:ℝ)^40≤E := by dsimp only [E]; nlinarith only [J0,ρ0,F0]
  have E72 : (128:ℝ)^4*(2*max 3 F+4)≤E := by
    dsimp only [E]
    rcases le_total 3 F with h|h
    · rw [max_eq_right h]; nlinarith only [J0,ρ0,F0]
    · rw [max_eq_left h]; nlinarith only [J0,ρ0,F0]
  have aE : E≤a := by simpa only [pow_zero,mul_one] using lo 0 (by decide)
  have aBig : (2:ℝ)^40≤a := Ebig.trans aE
  have aH : 16*H N≤Y*l := by
    have x := mul_le_mul_of_nonneg_right ((by norm_num : (1024:ℝ)≤2^40).trans aBig) Hl
    have e : a*H N=W N := rfl
    rw [e] at x
    linarith only [x,wy,le_mul_of_one_le_right yp.le l1]
  have widths : Y*l^24+H N*l^8≤(13/1024:ℝ)*log (N:ℝ) := by
    have c := (mul_le_mul_of_nonneg_right Ebig (pow_nonneg l0 24)).trans huge
    change (2:ℝ)^40*l^24≤a at c
    have bound := mul_le_mul_of_nonneg_right c wp.le
    rw [id] at bound
    norm_num only [show (2:ℝ)^40=1099511627776 by norm_num] at bound
    have p := mul_le_mul yW (le_refl (l^24)) (pow_nonneg l0 _) wp.le
    have q := mul_le_mul Wl (pow_le_pow_right₀ l1 (by decide : 8≤24)) (pow_nonneg l0 _) wp.le
    nlinarith only [bound,p,q,mul_nonneg wp.le (pow_nonneg l0 24)]
  have U4 : a^4≤(128:ℝ)^4*u^4 := (pow_le_pow_left₀ a0 uL 4).trans_eq (by ring)
  have chargeBits : (max 3 F)*log (N:ℝ)+2≤u^4 := by
    let c : ℝ := max 3 F
    have lb := lo 1 (by decide)
    rw [pow_one] at lb
    have bl := (mul_le_mul_of_nonneg_right E72 l0).trans lb
    have t : (128:ℝ)^4*(c+2)*lam N≤a := calc
      _≤(128:ℝ)^4*(c+2)*(2*l) := mul_le_mul_of_nonneg_left g.2.2.1 (by positivity)
      _≤_ := by change (128:ℝ)^4*(2*c+4)*l≤a at bl; nlinarith only [bl]
    have tt := mul_le_mul_of_nonneg_right t (pow_nonneg a0 3)
    have val : (128:ℝ)^4*((c+2)*log (N:ℝ))≤a^4 := by
      rw [nEq]
      nlinarith only [tt]
    have vv := le_of_mul_le_mul_left (val.trans U4) (by norm_num : (0:ℝ)<128^4)
    have zz := mul_le_mul_of_nonneg_left n1 (by norm_num : (0:ℝ)≤2)
    change c*log (N:ℝ)+2≤u^4
    linarith only [vv,zz,mul_one (2:ℝ),add_mul c (2:ℝ) (log (N:ℝ))]
  have Lupos : 0<Lu := log_pos (by linarith only [u8] : 1<8*u)
  have Lu1 : 1≤Lu := by
    have p := log_le_log (by norm_num : (0:ℝ)<(2:ℝ)^2)
      (by linarith only [u8] : (2:ℝ)^2≤8*u)
    rw [log_pow] at p
    norm_num only [Nat.cast_ofNat] at p
    change 2*log 2≤Lu at p
    have b : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    linarith only [p,b]
  have Zu := aR.large
  change log (2*(z:ℝ))≤Lu^5 at Zu
  have Lufive := pow_le_pow_left₀ Lupos.le aR.logUpper 5
  have zPos : 0<z := by
    have t := RoundedScoreCutoffs.ceilLog (show 0≤IntegerPhaseDenominator.a N from
      mul_nonneg (by have := sched.2.2.2.2.1; positivity) (log_nonneg g.1))
    exact t.1
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zPos
  have z1 : (1:ℝ)≤(z:ℝ) := Nat.one_le_cast.mpr zPos
  have zlog : log (z:ℝ)≤Lu^5 := by
    rw [log_mul (by norm_num) zr.ne'] at Zu
    linarith only [Zu,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have ylog : log (cutoff N:ℝ)=Y := cutoffLog N
  have yr : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ready (i : ℕ) (i24 : i≤24) : (256:ℝ)*l^i≤Y := by
    have fit := (mul_le_mul_of_nonneg_right ((by norm_num : (16384:ℝ)≤2^40).trans Ebig)
      (pow_nonneg l0 i)).trans (lo i i24)
    have aLe : a≤a^2 := le_self_pow₀ a1 (by decide : 2≠0)
    linarith only [fit,aLe,a2,wy]
  have inside : z≤cutoff N := Nat.cast_le.mp ((log_le_log_iff zr yr).mp
    (by rw [ylog]; nlinarith only [zlog,Lufive,ready 5 (by decide),pow_nonneg l0 5]))
  have Ulog : log (U:ℝ)≤Y := by
    have ul := aR.largeRange
    have s0 : 0≤IntegerPhaseDenominator.a N := mul_nonneg
      (by have := sched.2.2.2.2.1; positivity) (log_nonneg g.1)
    have high0 : 0≤RoundedScoreCutoffs.highLog ρ (H N) (IntegerPhaseDenominator.a N) z := by
      unfold RoundedScoreCutoffs.highLog
      exact mul_nonneg (mul_nonneg (by linarith only [ρ0]) (by positivity))
        (log_nonneg (by linarith only [z1]))
    have price := (RoundedScoreCutoffs.ceilLog high0).2.2
    change log (U:ℝ)≤RoundedScoreCutoffs.highLog ρ (H N) (IntegerPhaseDenominator.a N) z+log 2 at price
    change RoundedScoreCutoffs.highLog ρ (H N) (IntegerPhaseDenominator.a N) z+log 2≤J*u*Lu^5 at ul
    have grow := (mul_le_mul_of_nonneg_right
      (show 16384*J≤E by dsimp only [E];nlinarith only [J0,ρ0,F0]) (pow_nonneg l0 5)).trans
      (lo 5 (by decide))
    have paid := mul_le_mul_of_nonneg_right grow a0
    have uv := mul_le_mul uH Lufive (pow_nonneg Lupos.le 5) (by positivity : 0≤256*a)
    change u*Lu^5≤256*a*l^5 at uv
    have uv' := mul_le_mul_of_nonneg_left uv J0
    change log (U:ℝ)≤Y
    nlinarith only [ul,price,paid,uv',a2,wy]
  have Upos : 0<(U:ℝ) := by
    change 0<((RoundedScoreCutoffs.up _:ℕ):ℝ)
    exact (exp_pos _).trans_le (Nat.le_ceil _)
  have room : log ((U*max (z^IntegerPhaseDenominator.ν N) (cutoff N):ℕ):ℝ)≤2*Y := by
    have vBound : (IntegerPhaseDenominator.ν N:ℝ)≤2*l^2 := by
      have close := Nat.ceil_lt_add_one (sq_nonneg l)
      change (IntegerPhaseDenominator.ν N:ℝ)<l^2+1 at close
      linarith only [close,one_le_pow₀ (n := 2) l1]
    have b := mul_le_mul vBound (zlog.trans Lufive) (log_natCast_nonneg z)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg l))
    have zY := ready 7 (by decide)
    have edge : log ((z^IntegerPhaseDenominator.ν N:ℕ):ℝ)≤Y := by
      rw [Nat.cast_pow,log_pow]
      nlinarith only [b,zY,pow_nonneg l0 7]
    have znu : 0<((z^IntegerPhaseDenominator.ν N:ℕ):ℝ) := Nat.cast_pos.mpr (pow_pos zPos _)
    have mx : (z^IntegerPhaseDenominator.ν N:ℕ)≤cutoff N := Nat.cast_le.mp
      ((log_le_log_iff znu yr).mp (edge.trans_eq ylog.symm))
    have em : max (z^IntegerPhaseDenominator.ν N) (cutoff N)=cutoff N :=
      max_eq_right mx
    rw [em,Nat.cast_mul,log_mul Upos.ne' yr.ne',ylog]
    linarith only [Ulog]
  have lcut : 0<localScore u ∧ localScore u≤cutoff N ∧ u^10≤(localScore u:ℝ) ∧ log (localScore u:ℝ)≤21*Lu := by
    obtain ⟨p,lo,hi⟩ := RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤10) (log_nonneg u1))
    change 0<localScore u at p
    change 10*log u≤log (localScore u:ℝ) at lo
    change log (localScore u:ℝ)≤10*log u+log 2 at hi
    have logu : log u≤Lu := log_le_log up (by linarith only [up])
    have c : log (localScore u:ℝ)≤21*Lu := by linarith only [hi,logu,logTwo,Lu1]
    have lp : 0<(localScore u:ℝ) := Nat.cast_pos.mpr p
    refine ⟨p,?_,?_,c⟩
    · have castLe : (localScore u:ℝ)≤cutoff N := (log_le_log_iff lp yr).mp (by
        rw [ylog]
        have LL := aR.logUpper
        change Lu≤l at LL
        have lfit := ready 1 (by decide)
        rw [pow_one] at lfit
        linarith only [c,LL,lfit,l0])
      exact_mod_cast castLe
    · apply (log_le_log_iff (pow_pos up 10) lp).mp
      rw [log_pow]
      exact lo
  have gamma : (64*Lu/Y)≤1/u := by
    rw [div_le_div_iff₀ yp up]
    have ub := mul_le_mul aR.logUpper uH up.le l0
    change Lu*u≤l*(256*a) at ub
    have f := (mul_le_mul_of_nonneg_right
      ((by norm_num : (1048576:ℝ)≤2^40).trans Ebig) l0).trans
      (by simpa only [pow_one] using lo 1 (by decide))
    have m := mul_le_mul_of_nonneg_right f a0
    nlinarith only [ub,m,a2,wy]
  have tau : 64*Lu/Y≤ScaleUnitSieve.tau z := by
    have Lz : 0<log (2*(z:ℝ)) := log_pos (by linarith only [z1])
    rw [ScaleUnitSieve.tau,div_le_div_iff₀ yp Lz]
    have p := mul_le_mul aR.logUpper (Zu.trans Lufive) Lz.le l0
    nlinarith only [p,ready 6 (by decide),pow_nonneg l0 6]
  have spec : ρ*H N+IntegerPhaseDenominator.r N ρ≤log (N:ℝ)/2048 := by
    have aBound := sched.2.2.2.2.2.2.2.1
    have hb := sched.2.2.2.2.2.2.1
    have om : 13*B N*log (D N)≤H N := by
      have v := pow_le_pow_right₀ l1 (by decide : 5≤16)
      have l5 : 0≤l^5 := pow_nonneg l0 _
      change 8*B N*log (D N)≤l^5/4 at aBound
      change l^16≤H N at hb
      linarith only [aBound,hb,v,l5]
    have al : 2048*(3*ρ+1)≤a := (show 2048*(3*ρ+1)≤E by dsimp only [E];nlinarith only [J0,ρ0,F0]).trans aE
    have au : a≤a^2 := le_self_pow₀ a1 (by decide : 2≠0)
    have pay := mul_le_mul_of_nonneg_right (al.trans au) Hl
    have eq : a^2*H N=log (N:ℝ) := by rw [hEq,nEq];ring
    rw [eq] at pay
    unfold IntegerPhaseDenominator.r
    linarith only [pay,om]
  refine ⟨aH,widths,inside,?_,?_,?_,room,lcut,gamma,tau,spec⟩
  · intro j jp jN
    have jl := log_le_log (Nat.cast_pos.mpr jp) (Nat.cast_le.mpr jN)
    have c := mul_le_mul_of_nonneg_right (le_max_left (3:ℝ) F) (zero_le_one.trans n1)
    linarith only [IntegerInputScales.logSize jp,jl,c,chargeBits,n1]
  · have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    have e := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (secondBits N))
    change (secondBits N:ℝ)*(1/2)≤Y at e
    rw [cutoff,log2Power,Nat.cast_add,Nat.cast_ofNat]
    have c := mul_le_mul_of_nonneg_right (le_max_left (3:ℝ) F) (zero_le_one.trans n1)
    linarith only [e,yW,nW,c,chargeBits,n1]
  · exact (mul_le_mul (le_max_right (3:ℝ) F) nW wp.le
      (zero_le_one.trans ((by norm_num : (1:ℝ)≤3).trans (le_max_left _ _)))).trans
      (by linarith only [chargeBits])

/-- The attached window is the original physical progression, with the
full period. Its debt follows from its fitted width and the actual band
height. -/
theorem makeCell (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {k h K : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P b : ℕ) (ω : ℝ) (weight : ℕ→ℝ)
      (yP : cutoff N≤P) (ωpos : 0<ω)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    0<K → k=K*b → h.Coprime K → PhysicalPhases.supportedOn b h →
    (∀t,h.Coprime (w.residue t)) → 2*P≤childY N →
    ∃c : PositiveRetainedRectangle.Cell w h K (secondBits N),
      c.x=f.x ∧ c.ask=.band P ω weight yP ωpos wt ∧ c.debt=log (N:ℝ)/2048 := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometryPrices C C0 0,actualRanges,geometry,grows.eventually_ge_atTop 100000]
    with N geo rs g big
  intro k h K w f P b ω weight yP ωpos wt Kp split cop supp unit Py
  obtain ⟨xp,_,_,xl,_,_,_,fit,_,mlog,llog,_,_,_,_,_⟩ :=
    geo f K P Kp ⟨b,split⟩ yP Py
  let x := f.x
  let X : ℝ := (x:ℝ)+w.len
  let trim := log X-log (w.len:ℝ)
  let debt := log (N:ℝ)/2048
  let o : Request (secondBits N) := .band P ω weight yP ωpos wt
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have Xp : 0<X := add_pos_of_pos_of_nonneg xr (Nat.cast_nonneg _)
  have Xlog : log X≤log (x:ℝ)+log 2 := by
    have nn : (0:ℝ)≤w.len := Nat.cast_nonneg w.len
    have a := log_le_log Xp (by
      dsimp only [X]
      change 4*(w.len:ℝ)≤x at fit
      linarith only [fit,nn,xr] : X≤2*(x:ℝ))
    rw [log_mul (by norm_num) xr.ne'] at a
    linarith only [a]
  have pLog : log (P:ℝ)≤W N := by
    have p : 0<P := (Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP
    have top : P≤childY N := (by omega : P≤2*P).trans Py
    exact (log_le_log (Nat.cast_pos.mpr p) (Nat.cast_le.mpr top)).trans
      (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using rs.firstHigh)
  have wp := workPos N g.1 g.2.1
  have id : slopeScale N*W N=log (N:ℝ) := ShortDescent.workIdentity N
    (zero_lt_one.trans_le g.1) (zero_lt_one.trans_le g.2.1)
  have pay := mul_le_mul_of_nonneg_right (show 100000≤slopeScale N from big) wp.le
  rw [id] at pay
  have w1 : 1≤W N := by
    change 1≤slopeScale N*(slopeScale N*lam N)
    exact one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) (by
      apply one_le_mul_of_one_le_of_one_le (one_le_rpow g.1 (by norm_num)) g.2.1)
  let c : PositiveRetainedRectangle.Cell w h K (secondBits N) :=
    ⟨x,f.start,xp,f.period,b,split,cop,supp,unit,o,X,1,trim,debt,by push_cast; rfl,le_rfl,by
      dsimp only [trim]
      rw [log_one]
      ring_nf
      exact le_rfl
      ,by
      change 33*log ((w.period:ℝ)*1)-15*log X+15*log (P:ℝ)+32*trim≤ -32*debt
      rw [mul_one]
      dsimp only [trim,debt]
      change log (w.period:ℝ)≤(1/8:ℝ)*log (x:ℝ) at mlog
      change (15/16:ℝ)*log (x:ℝ)≤log (w.len:ℝ) at llog
      change log (N:ℝ)/64≤log (x:ℝ) at xl
      linarith only [mlog,Xlog,llog,pLog,pay,w1,logTwo,xl]⟩
  exact ⟨c,rfl,rfl,rfl⟩

/-- Every integer and analytic input of the original determinant-energy
theorem is supplied for the actual complete weighted parent band. -/
theorem signedParameters (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∃J : ℝ,0≤J ∧ ∀(v T u₀ : ℝ) (P₀ : ℕ),
    ∀ᶠ N : ℕ in atTop,∀ {k h K : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P b : ℕ) (weight : ℕ→ℝ) (yP : cutoff N≤P)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    0<K → k=K*b → h.Coprime K → PhysicalPhases.supportedOn b h →
    (∀t,h.Coprime (w.residue t)) → 2*P≤childY N →
    let e := secondBits N
    let u := FixedContentBand.index e f.x (2*P)
    ∃c : PositiveRetainedRectangle.Cell w h K e,
      c.x=f.x ∧ c.ask=.band P ω weight yP ωpos wt ∧ c.debt=log (N:ℝ)/2048 ∧ u₀≤u ∧ 8≤u ∧
      Nonempty (ScheduledSignedWindow.Parameters c N u (secondLog N) 1 J 3328 2050 v T P₀) := by
  obtain ⟨J,J0,comp⟩ := ComparableBoxIndices.uniform 256 1 2050 (by norm_num) (by norm_num) (by norm_num)
  let F : ℝ := 16*(exp 5/ω)
  have F0 : 0≤F := by dsimp only [F]; positivity
  refine ⟨J,J0,?_⟩
  intro v T u₀ P₀
  obtain ⟨u₁,refr⟩ := eventually_atTop.mp (CorrectedBandScale.reference 1 (by norm_num))
  let threshold : ℝ := max (max v T) (max (exp 81) (max u₀ u₁))
  filter_upwards [geometryPrices C C0 P₀,bandScales threshold,actualRanges,
    makeCell C C0,bandDensity rh grh C ω C0 ωpos,comp,
    integerPrices J 2050 F J0 (by norm_num) F0,ShortDescent.meshRange,
    childDeterminantSize,geometry] with N geo sadd rs make floor comparable numeric mesh det geom
  intro k h K w f P b weight yP wt Kp split cop supp unit Py e u
  let o : Request e := .band P ω weight yP ωpos wt
  let Y := secondLog N
  let G : ℝ := 2*f.x*cutoff N*K/w.len
  let γ := 64*TiltedPrimeBand.L u/Y
  let z := IntegerPhaseDenominator.z N
  let U := IntegerPhaseDenominator.U N 2050
  let τ := ScaleUnitSieve.tau z
  obtain ⟨c,cx,co,cd⟩ := make f P b ω weight yP ωpos wt Kp split cop supp unit Py
  obtain ⟨xp,_,hn,xl,xh,rl,ru,fits,quotient,_,_,pLarge,hLog,kLen,Gp,gLog⟩ :=
    geo f K P Kp ⟨b,split⟩ yP Py
  obtain ⟨old,u8,alo,ahi,Yp,_,all,γprice⟩ := sadd f.x P xp yP Py xl xh
  have up : 0<u := by linarith only [u8]
  have uone : 1≤u := by linarith only [u8]
  have wide : slopeScale N≤256*u := alo.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ)≤256) up.le)
  have ranges := comparable u wide ahi
  have ns := numeric u u8 alo ahi ranges
  have Kbound : K≤2*(childV N)^2 := (Nat.le_of_dvd f.kp ⟨b,split⟩).trans
    ((Nat.le_mul_of_pos_left k f.qp).trans f.det)
  have KN := (det K Kp Kbound).2
  have kb := ns.bits K Kp KN
  have hb := ns.bits h f.hp hn
  have γA : γ≤1/u := ns.scalarTilt
  have γτ : γ≤τ := ns.scoreTilt
  have gpay : G^γ≤u^(3328:ℝ) := γprice G Gp gLog
  have vv (p : ℕ) (pj : p∈CompleteBandMoment.band P) :
      let vp := FixedContentBand.index e f.x p
      let β := FixedContentBand.beta e f.x p
      u≤vp ∧ vp≤2*u ∧ threshold≤vp ∧ vp≤Y ∧ Y≤vp^4 ∧ 3/4≤β ∧ β≤1 ∧ 1-β≤γ := all p pj
  have ylog : log (((2^e:ℕ):ℝ))=Y := cutoffLog N
  have pLog (p : ℕ) (pj : p∈CompleteBandMoment.band P) :
      80≤TiltedPrimeBand.L (FixedContentBand.index e f.x p) := by
    have old' : threshold≤FixedContentBand.index e f.x p := (vv p pj).2.2.1
    have low := (le_max_left (exp 81) (max u₀ u₁)).trans
      ((le_max_right (max v T) _).trans old')
    have bnd := low.trans (le_mul_of_one_le_left ((exp_pos 81).trans_le low).le (by norm_num : (1:ℝ)≤8))
    have ln := log_le_log (exp_pos 81) bnd
    rw [log_exp] at ln
    exact (by norm_num : (80:ℝ)≤81).trans ln
  have bigP (p : ℕ) (pj : p∈CompleteBandMoment.band P) :
      80≤(TiltedPrimeBand.L (FixedContentBand.index e f.x p))^5 :=
    (pLog p pj).trans (le_self_pow₀ (by linarith only [pLog p pj]) (by decide : 5≠0))
  have ready : AllAnglePointCount.ready o v P₀ h K f.x w.len G γ := by
    refine ⟨pLarge,hLog,kLen,?_⟩
    intro p pj
    have pj' := (mem_filter.mp pj).1
    obtain ⟨_,_,old',lo,hi,_,_,tilt⟩ := vv p pj'
    have shift : log G≤log (((2^e:ℕ):ℝ))*(TiltedPrimeBand.L (FixedContentBand.index e f.x p))^5/2 := by
      rw [ylog]
      have a := mul_le_mul_of_nonneg_left (bigP p pj') Yp.le
      change log G≤26*Y at gLog
      linarith only [a,gLog,Yp.le]
    exact ⟨(le_max_left v T).trans ((le_max_left (max v T) _).trans old'),
      ylog.symm ▸ lo,ylog.symm ▸ hi,shift,tilt⟩
  have zfit : z≤2^e := ns.inside
  have u₀le : u₀≤u := (le_max_left u₀ u₁).trans
    ((le_max_right (exp 81) _).trans ((le_max_right (max v T) _).trans old))
  have u₁le : u₁≤u := (le_max_right u₀ u₁).trans
    ((le_max_right (exp 81) _).trans ((le_max_right (max v T) _).trans old))
  have pPar : ∀p∈SignedPhysicalScore.parents o h,
      SignedPhysicalScore.Scale T τ e f.x w.len z (IntegerPhaseDenominator.ν N) U p ∧
      u≤FixedContentBand.index e f.x p ∧ FixedContentBand.index e f.x p≤2*u ∧
      1/2≤FixedContentBand.beta e f.x p ∧ FixedContentBand.beta e f.x p≤1 ∧
      1-FixedContentBand.beta e f.x p≤1/u := by
    intro p pm
    have pm' : p∈CompleteBandMoment.band P := (mem_filter.mp pm).1
    let vp := FixedContentBand.index e f.x p
    obtain ⟨lo,hi,old',lowa,higha,bL,bU,ptilt⟩ := vv p pm'
    have ph : p≤childY N := (mem_Ioc.mp (mem_filter.mp pm').1).2.trans Py
    have pp : 0<p := (mem_filter.mp pm').2.pos
    have clamp : vp≤256*slopeScale N := by
      have uEq : vp*Y=log ((f.x:ℝ)/p) := by
        dsimp only [vp,FixedContentBand.index];rw [ylog,div_mul_cancel₀ _ Yp.ne']
      have logp := log_natCast_nonneg p
      rw [log_div (Nat.cast_pos.mpr xp).ne' (Nat.cast_pos.mpr pp).ne'] at uEq
      have wp := workPos N geom.1 geom.2.1
      have ip := ShortDescent.workIdentity N (zero_lt_one.trans_le geom.1) (zero_lt_one.trans_le geom.2.1)
      change slopeScale N*W N=log (N:ℝ) at ip
      rw [←ip] at xh
      apply le_of_mul_le_mul_right _ wp
      have a := mul_le_mul_of_nonneg_left rs.nextLow (up.trans_le lo).le
      change vp*(W N/64)≤vp*Y at a
      linarith only [uEq,logp,xh,a]
    have mL : slopeScale N≤4096*vp := by
      linarith only [alo,lo,(up.trans_le lo).le]
    obtain ⟨ml,mh⟩ := mesh vp ((w.len:ℝ)/f.x) mL clamp rl ru
    have rm : log ((U*max (z^IntegerPhaseDenominator.ν N) (2^e):ℕ):ℝ)≤
      log (((2^e:ℕ):ℝ))*(TiltedPrimeBand.L vp)^5 := by
      rw [ylog]
      have a := mul_le_mul_of_nonneg_left (bigP p pm') Yp.le
      have b := ns.meshRoom
      change log ((U*max (z^IntegerPhaseDenominator.ν N) (2^e):ℕ):ℝ)≤2*Y at b
      linarith only [b,a,Yp.le]
    have Tle := (le_max_right v T).trans ((le_max_left (max v T) _).trans old')
    have bt : -(FixedContentBand.beta e f.x p)≤ -1+τ := by linarith only [ptilt.trans γτ]
    exact ⟨⟨Tle,ylog.symm ▸ lowa,ylog.symm ▸ higha,ml,mh,rm,bt⟩,lo,hi,by linarith only [bL],bU,ptilt.trans γA⟩
  obtain ⟨zp,zy,zlo,zhi⟩ := ns.localCut
  have compare := refr u u₁le e f.x h (localScore u) o f.hp zp zy zlo zhi hb
    (fun p pm => ⟨(pPar p pm).2.2.2.1,(pPar p pm).2.2.2.2⟩)
  have densityLower : exp (-(2050*H N))≤SignedPhysicalScore.correctedRef o h f.x := by
    have b := floor f P weight yP wt Py
    change exp (-(1537*H N))≤ref o f.x h at b
    have h1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geom.1 (by norm_num)) geom.2.1
    have h2 : 2≤exp (H N) := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp (logTwo.trans h1)
    have paid := mul_le_mul_of_nonneg_right h2 (exp_pos (-(2050*H N))).le
    have weaker : exp (-(2049*H N))≤exp (-(1537*H N)) :=
      exp_le_exp.mpr (by linarith only [h1])
    have Eq : exp (H N)*exp (-(2050*H N))=exp (-(2049*H N)) := by rw [←exp_add]; congr 1; ring
    rw [Eq] at paid
    linarith only [compare,b,paid,weaker]
  have factor : AllAnglePointCount.factor o K≤2*u^8 := by
    have logP : log ((2*P:ℕ):ℝ)≤W N := (log_le_log
      (Nat.cast_pos.mpr (Nat.mul_pos (by decide) ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP)))
      (Nat.cast_le.mpr Py)).trans
      (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using rs.firstHigh)
    have mult : CompleteBandMoment.multiplier P ω≤u^4 := by
      unfold CompleteBandMoment.multiplier
      calc
        _=F*log ((2*P:ℕ):ℝ) := by dsimp only [F];ring
        _≤F*W N := mul_le_mul_of_nonneg_left logP F0
        _≤_ := ns.bandPrice
    have qq := mul_le_mul kb mult
      (mul_nonneg (mul_nonneg (by norm_num) (log_natCast_nonneg (2*P))) (div_nonneg (exp_pos _).le ωpos.le))
      (pow_nonneg up.le 4)
    change 1+(K.size:ℝ)*CompleteBandMoment.multiplier P ω≤2*u^8
    nlinarith only [qq,one_le_pow₀ (n := 8) uone]
  have nwidth : Y*(L N)^24+H N*(L N)^8≤log ((w.len:ℝ)/w.period) := by
    change (13/16:ℝ)*log (f.x:ℝ)≤log ((w.len:ℝ)/w.period) at quotient
    linarith only [ns.widths,xl,quotient]
  refine ⟨c,cx,co,cd,u₀le,u8,⟨?_⟩⟩
  rw [←cx] at fits
  have same : c.ask=o := co
  refine ⟨G,γ,localScore u,rs.bits,ranges.upper,ranges.logUpper,ns.logCutoff,nwidth,ranges.score,zfit,
    fits,?_,?_,ranges.small,ranges.large,hb,kb,ns.ybits,gpay,?_,ns.localCut,?_,ranges.smallRange,ranges.largeRange,?_,?_⟩
  · rw [cx]; exact le_rfl
  · rw [cx,same];exact ready
  · rwa [same]
  · rw [cx,same];exact pPar
  · rw [cx,same];exact densityLower
  · rw [cd];exact ns.spectral

/-- The signed arithmetic energy on a real marked-child cell of the
first internal parent level. The score uses the original rounded cutoffs. -/
theorem signedEnergy (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ {k h K : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P b : ℕ) (weight : ℕ→ℝ) (yP : cutoff N≤P)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    0<K → k=K*b → h.Coprime K → PhysicalPhases.supportedOn b h →
    (∀t,h.Coprime (w.residue t)) → 2*P≤childY N →
    let e := secondBits N
    let o : Request e := .band P ω weight yP ωpos wt
    SignedEnergyOnCell.value o f.x w.len h K (IntegerPhaseDenominator.z N) (IntegerPhaseDenominator.U N 2050)≤
      (SignedPhysicalScore.correctedRef o h f.x)^2*(D N)^(-8*B N+6701) := by
  obtain ⟨J,J0,pars⟩ := signedParameters rh grh C ω C0 ωpos
  obtain ⟨v,T,P₀,response⟩ := PrintedDeterminantEnergy.fromRH rh grh 1 J 3328
    (by norm_num) J0 (by norm_num)
  obtain ⟨u₀,use⟩ := eventually_atTop.mp response
  filter_upwards [pars v T u₀ P₀,IntegerInputScales.schedule 2050,
    IntegerPhaseDenominator.actual 2050 (by norm_num),actualRanges,geometry]
    with N arb sc den geo geom
  intro k h K w f P b weight yP wt Kp split cop supp unit Py e o
  obtain ⟨c,cx,co,_,lower,u8,⟨p⟩⟩ := arb f P b weight yP wt Kp split cop supp unit Py
  let Y := secondLog N
  let u := FixedContentBand.index e f.x (2*P)
  have hm : h≤w.period := by
    rw [c.step]
    exact Nat.le_mul_of_pos_right h f.kp
  have lp := (Nat.mul_pos (by decide : 0<2) w.pp).trans_le w.wide
  obtain ⟨_,_,_,half,_,ord,ord',edge,small,_,_,_⟩ :=
    den Y u h w.period w.len f.hp hm lp u8 p.upperIndex p.logs p.logCutoff p.mesh
  have ht : H N*(L N)^8≤log ((w.len:ℝ)/h) := by
    have cmp := div_le_div_of_nonneg_left (Nat.cast_nonneg w.len : (0:ℝ)≤w.len)
      (Nat.cast_pos.mpr f.hp) (Nat.cast_le.mpr hm)
    have ml := p.mesh.trans (log_le_log (div_pos (Nat.cast_pos.mpr lp) (Nat.cast_pos.mpr w.pp)) cmp)
    have Yp : 0<Y := (div_pos (workPos N geom.1 geom.2.1) (by norm_num : (0:ℝ)<64)).trans_le geo.nextLow
    linarith only [ml,mul_nonneg Yp.le (pow_nonneg (by linarith only [sc.2.1] : 0≤L N) 24)]
  obtain ⟨d8,l16,_,_,_,_,Hv,Ahi,ρhi,tc⟩ := sc
  have aa : 0≤IntegerPhaseDenominator.a N := by
    unfold IntegerPhaseDenominator.a
    exact mul_nonneg (by unfold B; positivity) (log_nonneg geom.1)
  have eq := use u lower k h K e w c (IntegerPhaseDenominator.ko N Y)
    (IntegerPhaseDenominator.ν N) p.z₀ p.G p.γ (D N) (B N) (L N) (H N) 2050
    f.kp f.hp Kp p.size d8 p.upperIndex aa Ahi (by linarith only [l16]) Hv (by norm_num) ρhi p.score tc ht
    p.inside p.fits p.budget p.scalar p.zSmall p.zLarge p.hbits p.Kbits p.ybits p.tilt p.band
    p.cutoff.1 p.cutoff.2.1 p.cutoff.2.2.1 p.cutoff.2.2.2 ord ord' edge half small
    p.parents p.smallRange p.largeRange p.density
  change SignedEnergyOnCell.value c.ask c.x w.len h K (IntegerPhaseDenominator.z N)
    (IntegerPhaseDenominator.U N 2050)≤_ at eq
  rw [cx,co] at eq
  norm_num at eq ⊢
  exact eq

/-- A separated physical rectangle with its original Gaussian weights.
The residual depends only on the observation, its multiplier and the
radial cell. The complete octave is fixed before seeing the field. -/
theorem signedRectangle (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∃A : ℝ,0≤A ∧ ∀ᶠ N : ℕ in atTop,∀
      (g : BinaryCoefficientLaw.Geometry) (n : ℕ) (r : CoefficientPhaseLattice.Root g n)
      (a : PhysicalCoefficientGrid.Input g n r) (form : PhysicalCommonContent.FieldForm g n r a),
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    |(g.a:ℝ)/g.b|≤11/12 → |(g.A:ℝ)/g.B|≤11/12 →
    1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    ∀ (I : CoefficientCellLaw.leftInterval g n r a) (J : CoefficientCellLaw.rightInterval g n r a)
      (L : Fit N C (CoefficientCellLaw.leftWindow g n r a I) a.h.natAbs)
      (V : Fit N C (CoefficientCellLaw.rightWindow g n r a J) a.h'.natAbs)
      (P P' : ℕ) (weight weight' : ℕ→ℝ) (yP : cutoff N≤P) (yP' : cutoff N≤P')
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1)
      (wt' : ∀p∈CompleteBandMoment.band P',ω≤weight' p ∧ weight' p≤1),
    2*P≤childY N → 2*P'≤childY N →
    let l := CoefficientCellLaw.leftWindow g n r a I
    let t := CoefficientCellLaw.rightWindow g n r a J
    let X := ShortScorePhysicalWidth.outer N L.q a.h.natAbs L.b L.t
    let Y := ShortScorePhysicalWidth.outer N V.q a.h'.natAbs V.b V.t
    X=8*(N.size:ℝ)^11*l.width → |l.center|≤X →
    Y=8*(N.size:ℝ)^11*t.width → |t.center|≤Y →
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let o' : Request (secondBits N) := .band P' ω weight' yP' ωpos wt'
    let d := SignedPhysicalScore.correctedRef o a.h.natAbs L.x
    let d' := SignedPhysicalScore.correctedRef o' a.h'.natAbs V.x
    let f := PhysicalPhaseBudget.residual (test o) L.x l.len a.h.natAbs
      (IntegerPhaseDenominator.z N) (IntegerPhaseDenominator.U N 2050) d
    let f' := PhysicalPhaseBudget.residual (test o') V.x t.len a.h'.natAbs
      (IntegerPhaseDenominator.z N) (IntegerPhaseDenominator.U N 2050) d'
    let H := PhysicalCellCover.ground g n r a I J
    let W := PhysicalCoefficientGrid.weight g n r a
    let F := CoefficientCellLaw.tests g n r a f f'
    |∑p∈H,W p*F (CoefficientRectangles.point g n r p)|≤
      74*(SignedCellNormalization.envelope A 3328 (D N)*d*
        (SignedCellNormalization.envelope A 3328 (D N)*d'))*(D N)^(-8*B N)*∑p∈H,W p := by
  obtain ⟨J₀,Jpos,pars⟩ := signedParameters rh grh C ω C0 ωpos
  obtain ⟨v,T,P₀,u₀,response⟩ := ScheduledSignedWindow.fromRH rh grh 1 J₀ 3328 2050
    (by norm_num) Jpos (by norm_num) (by norm_num)
  obtain ⟨A,Az,rect⟩ := PhysicalArithmeticRectangle.actual grh
  refine ⟨A,Az,?_⟩
  filter_upwards [pars v T u₀ P₀,response,axisGeometry rh C C0,ShortDescent.fifthOscillation,
    ShortDescent.logarithmBudget 4096 (by norm_num) 4 (by norm_num : (0:ℝ)<13/100),
    IntegerInputScales.schedule 2050,IntegerInputScales.bits,geometry] with N params use axis osc reserve sc bits geo
  intro g n r a form unit₁ unit₂ slope₁ slope₂ gap I J L V P P' weight weight' yP yP' wt wt' Py Py'
    l t X Y ext1 center1 ext2 center2 o o' d d' f f' ground weightLaw F
  let e := secondBits N
  obtain ⟨K,b,Kp,split,cop,cop',supp,supp'⟩ := FifthFittedRectangle.sharedSplit g n r a form
  obtain ⟨lh,rh'⟩ := FifthSignedRectangle.nativeUnits g n r a I J unit₁ unit₂
  obtain ⟨c,cx,co,_,uL,u8,⟨pl⟩⟩ := params L P b weight yP wt Kp split cop supp lh Py
  obtain ⟨c',cx',co',_,uL',u8',⟨pr⟩⟩ := params V P' b weight' yP' wt' Kp split cop' supp' rh' Py'
  obtain ⟨bl⟩ := use _ (secondLog N) r.k.natAbs _ _ e l c uL L.kp L.hp Kp pl
  obtain ⟨br⟩ := use _ (secondLog N) r.k.natAbs _ _ e t c' uL' V.kp V.hp Kp pr
  obtain ⟨_,_,xl,yl⟩ := axis _ _ l L ext1 center1
  obtain ⟨_,_,xr,yr⟩ := axis _ _ t V ext2 center2
  let R := 32*(N.size:ℝ)^11
  let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
  let ε := 2*(Real.pi*(10*R*δ/(PhysicalCoefficientGrid.sinAngle g n)^2))
  let q := (D N)^(-8*B N)
  have R0 : 0≤R := mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
  have δ0 : 0≤δ := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) (exp_pos _).le
  have ε0 : 0≤ε := mul_nonneg (by norm_num) (mul_nonneg pi_pos.le
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) R0) δ0) (sq_nonneg _)))
  have tiny : ε≤exp (-(999*ShortDescent.rate N)) := by
    convert osc g n _ _ R δ rfl rfl slope₁ slope₂ gap R0 le_rfl δ0 le_rfl using 1
    ring
  have eHalf : ε≤1/2 := by
    apply tiny.trans
    have r1 : 1≤ShortDescent.rate N := one_le_rpow geo.1 (by norm_num)
    have le := exp_le_exp.mpr (show -(999*ShortDescent.rate N)≤ -log 2 by linarith only [r1,logTwo])
    exact le.trans_eq (by rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),inv_eq_one_div])
  have Dp := zero_lt_one.trans_le geo.1
  have lz : 0≤IntegerInputScales.L N := by linarith only [sc.2.1]
  have logD : log (D N)≤IntegerInputScales.L N := log_le_log Dp (by change D N≤2*D N; linarith only [Dp])
  have main := mul_le_mul bits logD (log_nonneg geo.1) (mul_nonneg (by norm_num : (0:ℝ)≤512) (pow_nonneg lz 3))
  have angular : ε≤q := by
    apply tiny.trans
    change exp (-(999*ShortDescent.rate N))≤(D N)^(-8*B N)
    rw [rpow_def_of_pos Dp,exp_le_exp]
    change 4096*(IntegerInputScales.L N)^4≤ShortDescent.rate N at reserve
    have t0 : 0≤ShortDescent.rate N := rpow_nonneg Dp.le _
    nlinarith only [main,reserve,t0]
  have Hz : 0≤H N := mul_nonneg (rpow_nonneg Dp.le _) (zero_le_one.trans geo.2.1)
  have B1 := sc.2.2.2.2.1
  obtain ⟨bl0,q0,q1,enl,erl0,erl,pkl,abl0,abl⟩ := SignedCellNormalization.budgets
    bl Az (by norm_num) (by norm_num) Hz B1 geo.1 (by linarith only [u8]) pl.upperIndex
  obtain ⟨br0,_,_,enr,err0,err,pkr,abr0,abr⟩ := SignedCellNormalization.budgets
    br Az (by norm_num) (by norm_num) Hz B1 geo.1 (by linarith only [u8']) pr.upperIndex
  rw [cx,co] at bl0 enl erl pkl abl
  rw [cx',co'] at br0 enr err pkr abr
  have price := PhysicalRectangleBudget.normalized bl0 br0 q0 q1 ε0 eHalf angular
    enl enr erl0 err0 pkl pkr erl err abr0 abl abr
  have localBound := rect g n r a form K (2^e) (2^e) Kp ⟨b,split⟩ I J bl.b br.b R δ
    bl.epsPos bl.epsSmall br.epsPos br.epsSmall (by linarith only [eHalf] : ε<1)
    xl xr yl yr
  have le : bl.b.residual=f := by
    rw [bl.residual]
    unfold ScheduledSignedWindow.actualResidual
    rw [cx,co]
  have ri : br.b.residual=f' := by
    rw [br.residual]
    unfold ScheduledSignedWindow.actualResidual
    rw [cx',co']
  rw [le,ri] at localBound
  exact localBound.trans
    (mul_le_mul_of_nonneg_right price (sum_nonneg (fun p _ => (exp_pos _).le)))

/-- Transfer the band reference from the retained cell to its true
outer radius. The integer outer anchor is the floor of the same
coefficient width, and the change of density is a fixed power of D. -/
theorem radialCharge (C vr : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ {k h : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P : ℕ) (ω : ℝ) (weight : ℕ→ℝ)
      (yP : cutoff N≤P) (ωpos : 0<ω)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    2*P≤childY N →
    let X := ⌊ShortScorePhysicalWidth.outer N f.q h f.b f.t⌋₊
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    0<X ∧ RadialReferenceCharge.admitted o vr (log ((X:ℝ)/f.x)) (32*(C+1)*L N) X f.x h := by
  obtain ⟨J,_,comparison⟩ := ComparableBoxIndices.uniform 256 1 2050
    (by norm_num) (by norm_num) (by norm_num)
  let lower := max vr (exp (2*(C+2)+81))
  filter_upwards [retainedEndpoint C C0,dividedSaddles lower,comparison,actualRanges]
    with N ep saddle ind rs
  intro k h w f P ω weight yP ωpos wt Py X o
  let R := ShortScorePhysicalWidth.outer N f.q h f.b f.t
  let x := f.x
  let Y := secondLog N
  obtain ⟨Rp,_,_,x13,xL,xU⟩ := ep f.q h f.b f.t f.l f.qp f.hp f.qY f.strip f.box
    f.slope0 f.slope1 f.height f.lo f.hi
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rr : 0<R := Rp
  have lpos : 0<f.l := (div_pos rr (mul_pos (by norm_num) (rpow_pos_of_pos yp C))).trans_le f.lo
  have two : 2≤f.l := by
    have le := Nat.floor_le lpos.le
    have hh : (13:ℝ)≤(⌊f.l⌋₊:ℕ) := Nat.cast_le.mpr x13
    linarith only [le,hh]
  have xp : 0<x := (by decide : 0<13).trans_le x13
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have xX : x≤X := Nat.floor_mono f.hi
  have Xp : 0<X := xp.trans_le xX
  have Xr : 0<(X:ℝ) := Nat.cast_pos.mpr Xp
  have Y1 : 3≤Y := by
    have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    have b : (64:ℝ)≤secondBits N := Nat.cast_le.mpr rs.bits
    have d := mul_le_mul b l2 (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg (secondBits N))
    change 64*(1/2:ℝ)≤Y at d
    linarith only [d]
  have Yp := (by norm_num : (0:ℝ)<3).trans_le Y1
  have den : 1≤2*(cutoff N:ℝ)^C := (by norm_num : (1:ℝ)≤2).trans
    (le_mul_of_one_le_right (by norm_num : (0:ℝ)≤2)
      (one_le_rpow (Nat.one_le_cast.mpr (Nat.pow_pos (by decide : 0<(2:ℕ)))) C0))
  obtain ⟨_,_,_,_,_,XU⟩ := ep f.q h f.b f.t R f.qp f.hp f.qY f.strip f.box
    f.slope0 f.slope1 f.height (div_le_self rr.le den) le_rfl
  have XL := xL.trans (log_le_log xr (Nat.cast_le.mpr xX))
  have half : f.l/2≤(x:ℝ) := by
    have hf := Nat.lt_floor_add_one f.l
    change f.l<(x:ℝ)+1 at hf
    linarith only [two,hf]
  have bound := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (rpow_pos_of_pos yp C))).mp f.lo
  have radius : (X:ℝ)≤4*(cutoff N:ℝ)^C*x := by
    have c := mul_le_mul_of_nonneg_right half (rpow_nonneg yp.le C)
    have hi := Nat.floor_le rr.le
    change (X:ℝ)≤R at hi
    nlinarith only [c,hi,bound]
  have span : 0≤log ((X:ℝ)/x) ∧ log ((X:ℝ)/x)≤(C+1)*Y := by
    have b := log_le_log (div_pos Xr xr) ((div_le_iff₀ xr).mpr radius)
    rw [log_mul (by norm_num) (rpow_pos_of_pos yp C).ne',log_rpow yp,cutoffLog N] at b
    refine ⟨log_nonneg ((one_le_div xr).mpr (Nat.cast_le.mpr xX)),?_⟩
    linarith only [b,Y1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  refine ⟨Xp,?_⟩
  intro p pj
  have pm := (mem_filter.mp pj).1
  have pp := (mem_filter.mp pm).2.pos
  have ple : p≤childY N := (mem_Ioc.mp (mem_filter.mp pm).1).2.trans Py
  have left := saddle x p xp pp xL xU ple
  let u := FixedContentBand.index (secondBits N) X p
  let β := FixedContentBand.beta (secondBits N) X p
  obtain ⟨large,lo,hi,low,high,_,bu,tilt⟩ := saddle X p Xp pp XL XU ple
  have boundu : slopeScale N≤256*u := by
    have top : exp (2*(C+2)+81)≤u := (le_max_right vr _).trans large
    have up := (exp_pos (2*(C+2)+81)).trans_le top
    exact lo.trans (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ)≤256) up.le)
  have logUpper := (ind u boundu hi).logUpper
  have Lub : 2*(C+2)≤TiltedPrimeBand.L u := by
    have top : exp (2*(C+2)+81)≤u := (le_max_right vr _).trans large
    have up := (exp_pos (2*(C+2)+81)).trans_le top
    have b := log_le_log (exp_pos _) (top.trans (le_mul_of_one_le_left up.le (by norm_num : (1:ℝ)≤8)))
    rw [log_exp] at b
    change _≤TiltedPrimeBand.L u at b
    linarith only [b]
  have fits : p≤x := by
    have lp : 0<FixedContentBand.index (secondBits N) x p :=
      (exp_pos _).trans_le ((le_max_right vr _).trans left.1)
    have eq : FixedContentBand.index (secondBits N) x p*Y=log ((x:ℝ)/p) := by
      unfold FixedContentBand.index
      change log ((x:ℝ)/p)/log (cutoff N:ℝ)*Y=_
      rw [cutoffLog N,div_mul_cancel₀ _ Yp.ne']
    have con : 1≤(x:ℝ)/p := (log_nonneg_iff (div_pos xr (Nat.cast_pos.mpr pp))).mp
      (eq ▸ (mul_pos lp Yp).le)
    exact Nat.cast_le.mp ((one_le_div (Nat.cast_pos.mpr pp : (0:ℝ)<p)).mp con)
  have ylog : log (((2^secondBits N:ℕ):ℝ))=Y := cutoffLog N
  refine ⟨pp,fits,(le_max_left vr _).trans large,ylog.symm ▸ low,ylog.symm ▸ high,?_,?_⟩
  · rw [abs_of_nonneg span.1,ylog]
    have cap := Lub.trans (le_self_pow₀ (by linarith only [Lub,C0]) (by decide : 5≠0))
    have a := mul_le_mul_of_nonneg_left cap Yp.le
    nlinarith only [span.2,a,Yp.le]
  · have z : 0≤1-β := sub_nonneg.mpr bu
    have p := mul_le_mul_of_nonneg_left span.2 z
    have q := mul_le_mul_of_nonneg_right tilt (by linarith only [C0] : 0≤C+1)
    have b := mul_le_mul_of_nonneg_left logUpper (by linarith only [C0] : 0≤32*(C+1))
    nlinarith only [p,q,b]

/-- The prepared axis on a fitted cell, using its real outer anchor
and physical centre and width. -/
theorem prepared (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∃J : ℝ,0≤J ∧ ∀(v T vr u₀ : ℝ) (P₀ : ℕ),
    ∀ᶠ N : ℕ in atTop,∀ {k h K : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P b : ℕ) (weight : ℕ→ℝ) (yP : cutoff N≤P)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    0<K → k=K*b → h.Coprime K → PhysicalPhases.supportedOn b h →
    (∀t,h.Coprime (w.residue t)) → 2*P≤childY N →
    let R := ShortScorePhysicalWidth.outer N f.q h f.b f.t
    R=8*(N.size:ℝ)^11*w.width → |w.center|≤R →
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
    0<⌊R⌋₊ ∧ Nonempty (SignedPhysicalPlane.Prepared (h:=h) (K:=K) w f.kp o
      N (secondLog N) 1 J 3328 2050 v T vr u₀ (32*(N.size:ℝ)^11) δ
      (32*(C+1)*L N) P₀ ⌊R⌋₊) := by
  obtain ⟨J,J0,physical⟩ := signedParameters rh grh C ω C0 ωpos
  refine ⟨J,J0,?_⟩
  intro v T vr u₀ P₀
  filter_upwards [physical v T u₀ P₀,radialCharge C vr C0,axisGeometry rh C C0]
    with N params radial axis
  intro k h K w f P b weight yP wt Kp split cop supp unit Py R ext center o δ
  obtain ⟨c,cx,co,_,ule,_,⟨p⟩⟩ := params f P b weight yP wt Kp split cop supp unit Py
  obtain ⟨pos,s⟩ := radial f P ω weight yP ωpos wt Py
  obtain ⟨_,_,spread,coords⟩ := axis k h w f ext center
  have charge : RadialReferenceCharge.admitted o vr (log ((⌊R⌋₊:ℕ)/((c.x:ℕ):ℝ)))
      (32*(C+1)*L N) ⌊R⌋₊ c.x h := by
    rw [cx]
    exact s
  exact ⟨pos,⟨⟨_,c,co,ule,p,charge,spread,coords⟩⟩⟩

theorem anchorPrices (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    (C ω : ℝ) (C0 : 0≤C) (ωpos : 0<ω) :
    ∀ᶠ N : ℕ in atTop,∀ {k h : ℕ} {w : SignedCellTransport.Window k}
      (f : Fit N C w h) (P : ℕ) (weight : ℕ→ℝ) (yP : cutoff N≤P)
      (wt : ∀p∈CompleteBandMoment.band P,ω≤weight p ∧ weight p≤1),
    2*P≤childY N →
    let X := ⌊ShortScorePhysicalWidth.outer N f.q h f.b f.t⌋₊
    let o : Request (secondBits N) := .band P ω weight yP ωpos wt
    let d := SignedPhysicalScore.correctedRef o h f.x
    let refX := ref o X h
    0≤d ∧ d≤(h.size:ℝ)*exp (4+32*(C+1)*L N)*refX ∧ exp (-(1538*H N))≤refX := by
  obtain ⟨vr,bound⟩ := RadialReferenceCharge.actual rh
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometryPrices C C0 0,radialCharge C vr C0,bandDensity rh grh C ω C0 ωpos,
    dividedSaddles 1,actualRanges,geometry,grows.eventually_ge_atTop (64*(C+1)+4)]
    with N geo rad floor saddle rs geom big
  intro k h w f P weight yP wt Py X o d refX
  obtain ⟨xp,_,_,xl,xh,_,_,_,_,_,_,_,_,_,_,_⟩ := geo f k P f.kp (dvd_refl _) yP Py
  obtain ⟨xp',data⟩ := rad f P ω weight yP ωpos wt Py
  have comparison := bound (secondBits N) X f.x h o (32*(C+1)*L N) rs.bits xp' xp data
  have good : ∀p∈SignedPhysicalScore.parents o h,0<FixedContentBand.beta (secondBits N) f.x p := by
    intro p mem
    have pg : p∈CompleteBandMoment.band P := (mem_filter.mp mem).1
    have pp := (mem_filter.mp pg).2.pos
    have ph := (mem_Ioc.mp (mem_filter.mp pg).1).2.trans Py
    have b := (saddle f.x p xp pp xl xh ph).2.2.2.2.2.1
    exact (by norm_num : (0:ℝ)<3/4).trans_le b
  have ceil := UnitReferenceCeiling.reference o h f.x f.hp good
  have ht := floor f P weight yP wt Py
  change exp (-(1537*H N))≤ref o f.x h at ht
  have cost : 4+32*(C+1)*L N≤H N := by
    change 64*(C+1)+4≤slopeScale N at big
    change _≤slopeScale N*lam N
    have cost1 := mul_le_mul_of_nonneg_right big (zero_le_one.trans geom.2.1)
    have cost2 := mul_le_mul_of_nonneg_left geom.2.2.2.1 (by linarith only [C0] : 0≤32*(C+1))
    linarith only [cost1,cost2,geom.2.1]
  have fz := refNonneg o X h
  have c := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr cost) fz)
  refine ⟨ceil.1,?_,?_⟩
  · exact ceil.2.trans ((mul_le_mul_of_nonneg_left comparison (Nat.cast_nonneg h.size)).trans_eq
      (mul_assoc (h.size:ℝ) _ _).symm)
  · have lower := (ht.trans comparison).trans c
    have moved : exp (-(1537*H N))/exp (H N)≤refX :=
      (div_le_iff₀ (exp_pos (H N))).mpr (by simpa only [mul_comm] using lower)
    rw [←exp_sub,show -(1537*H N)-H N=-(1538*H N) by ring] at moved
    exact moved

end FirstInternalWeighted

#print axioms FirstInternalWeighted.dividedSaddles
#print axioms FirstInternalWeighted.geometryPrices
#print axioms FirstInternalWeighted.bandScales
#print axioms FirstInternalWeighted.actualFullContent
#print axioms FirstInternalWeighted.sharpDensityFloor
#print axioms FirstInternalWeighted.dividedDensity
#print axioms FirstInternalWeighted.bandDensity
#print axioms FirstInternalWeighted.integerPrices
#print axioms FirstInternalWeighted.makeCell
#print axioms FirstInternalWeighted.signedParameters
#print axioms FirstInternalWeighted.signedEnergy
#print axioms FirstInternalWeighted.signedRectangle
#print axioms FirstInternalWeighted.radialCharge
#print axioms FirstInternalWeighted.prepared
#print axioms FirstInternalWeighted.anchorPrices
