module

public import MainRoutedRational

@[expose] public section

/-! Astra 6.2. Individual rationally tagged original source populations on
the printed integer routes. -/
noncomputable section
namespace MainRoutedOwn
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open MainRoutedSchedule MainRoutedRational FifthOwnRationalPopulation
open FifthHighBoxes (E)
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1700000

def divided (N : ℕ) (j : Fin 5) (p : ℕ) :=
  tops (fieldHeight N) (sourceWidth N j) p

def index (N : ℕ) (j : Fin 5) (p : ℕ) :=
  log (divided N j p:ℝ)/log (rationalCutoff N:ℝ)

theorem ownInputs : ∀ᶠ N : ℕ in atTop,∀ j p,Tagged N j p →
    let M := fieldHeight N
    let V := sourceWidth N j
    let y := rationalCutoff N
    let X := divided N j p
    let Y := log (y:ℝ)
    let u := index N j p
    32≤M ∧ 32≤V ∧ 64≤rationalBits N ∧ max (max p y) V≤3*M/4 ∧
    1≤X ∧ X*V≤M^2 ∧ (3/10:ℝ)*workScale N≤log (X:ℝ) ∧ log (X:ℝ)≤2*workScale N ∧
    rootScale N≤4096*u ∧ u≤rootScale N ∧ u≤Y ∧ Y≤u^4 ∧ (X:ℝ)=exp (u*Y) ∧
    log ((M:ℝ)*(V:ℝ)/(8*p))-log 2≤log (X:ℝ) ∧
    workScale N/5000≤2*log (V:ℝ)-log (p:ℝ) := by
  have al := IntegerInputScales.powers 1
  filter_upwards [MainRoutedRational.actualGuards,actualBands,windowBounds,mainRanges,
    MainInternalPhysicalScale.bounds,workTop.eventually_ge_atTop 10000,timeTop.eventually_ge_atTop 1000,
    scaleTop.eventually_ge_atTop (2200*4096^4+1),IntegerInputScales.geometry,al] with
    N guards bands wins main phys Wbig Hbig xHuge geo al
  intro j p hp M V y X Y u
  obtain ⟨pp,s,hs,hp⟩ := hp
  let x := rootScale N
  let W := workScale N
  have g := guards j s hs
  have b := bands j s hs
  have hpU := (mem_Ioc.mp hp).2
  have ps : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le g.fieldLarge)
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le g.widthLarge)
  have Hp : 0<H N := by linarith only [Hbig]
  have xp : 0<x := by linarith only [xHuge]
  have Wp : 0<W := by linarith only [Wbig]
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l2U : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have sup : (s:ℝ)≤topBits N := by
    have w := (wins j s hs).2
    have a := mul_le_mul_of_nonneg_right (xfracRange j).2 (Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)
    linarith only [w,a,(Nat.cast_nonneg (topBits N) : (0:ℝ)≤topBits N)]
  have s1 : 1≤s := by
    by_contra! hh
    have h := b.routeLow
    have z : s=0 := by omega
    rw [z] at h
    simp only [Nat.zero_sub,pow_zero] at h
    exact (not_lt.mpr (Nat.succ_le_of_lt (Nat.pow_pos (by decide) : 0<childCeiling N j))) h
  have ev : 2^s=2*lowEdge s := by
    conv_lhs => rw [←Nat.sub_add_cancel s1]
    rw [pow_succ,mul_comm]
    rfl
  have p3 : p≤3*M/4 := hpU.trans (ev.trans_le g.upperTag)
  have y3 : y≤3*M/4 := g.tagAboveSmooth.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans g.upperTag)
  have room : max (max p y) V≤3*M/4 := max_le (max_le p3 y3) g.widthPrime
  have psmall : log (p:ℝ)≤(698/1000:ℝ)*W := by
    have pL := log_le_log ps (Nat.cast_le.mpr hpU)
    rw [Nat.cast_pow,Nat.cast_ofNat, log_pow] at pL
    exact (pL.trans (mul_le_mul_of_nonneg_right sup l2.le)).trans phys.top
  have vsmall : log (V:ℝ)≤(350/1000:ℝ)*W := by
    have z := b.widthSmall
    have w : E (topBits N)≤(698/1000:ℝ)*W := phys.top
    linarith only [z,w,Wp]
  have vlag : (3/500:ℝ)*W≤log (V:ℝ) := by
    have z := b.widthLarge
    have w : (3/5:ℝ)*W≤E (topBits N) := main.1
    linarith only [z,w]
  let T := (M:ℝ)*V/(8*p)
  let t := log T
  have denPos : 0<(8:ℝ)*p := mul_pos (by norm_num) ps
  have Tp : 0<T := div_pos (mul_pos mp vp) denPos
  have teq : t=log (M:ℝ)+log (V:ℝ)-log 8-log (p:ℝ) := by
    dsimp only [t,T]
    rw [log_div (mul_pos mp vp).ne' denPos.ne',log_mul mp.ne' vp.ne',log_mul (by norm_num) ps.ne']
    ring
  have mlo : W≤log (M:ℝ) := g.fieldLog
  have mup : log (M:ℝ)≤(121/100:ℝ)*W := phys.height
  have tl : (307/1000:ℝ)*W≤t := by
    linarith only [teq,mlo,vlag,psmall,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  have th : t≤2*W := by
    linarith only [teq,mup,vsmall,Wp,(log_nonneg (by norm_num : (1:ℝ)≤8)),
      (log_nonneg (by exact_mod_cast pp.one_lt.le : (1:ℝ)≤p))]
  have tBig : log 2≤t := by linarith only [tl,Wbig,l2U]
  have floor : X=⌊exp t⌋₊ := by
    change tops M V p=_
    rw [topsFloor M V p pp.pos,show exp t=T from exp_log Tp]
  obtain ⟨X0,Xlo,Xhi⟩ := floorExpLog tBig
  rw [←floor] at X0 Xlo Xhi
  have Xl : (3/10:ℝ)*W≤log (X:ℝ) := by linarith only [tl,Wbig,Xlo,l2U]
  have Xu : log (X:ℝ)≤2*W := Xhi.trans th
  have Ylo : 1000*H N≤Y := main.2.2.2.2.2.2.1
  have Yhi : Y≤1100*H N := main.2.2.2.2.2.2.2
  have Yp : 0<Y := (mul_pos (by norm_num) Hp).trans_le Ylo
  have e64 : 64≤rationalBits N := by
    have r : Y=(rationalBits N:ℝ)*log 2 := by simp [Y,y,rationalCutoff,log_pow]
    have v := mul_le_mul_of_nonneg_left l2U (Nat.cast_nonneg (rationalBits N) : (0:ℝ)≤rationalBits N)
    exact_mod_cast (show (64:ℝ)≤rationalBits N by linarith only [v,r,Ylo,Hbig])
  have ul : x≤4096*u := by
    change x≤4096*(log (X:ℝ)/Y)
    rw [←mul_div_assoc,le_div_iff₀ Yp]
    have c := mul_le_mul_of_nonneg_left Yhi xp.le
    change x*Y≤x*(1100*H N) at c
    change (3/10:ℝ)*(x*H N)≤log (X:ℝ) at Xl
    nlinarith only [c,Xl,mul_pos xp Hp]
  have uh : u≤x := by
    change log (X:ℝ)/Y≤x
    apply (div_le_iff₀ Yp).mpr
    have q := mul_le_mul_of_nonneg_left Ylo xp.le
    change log (X:ℝ)≤2*(x*H N) at Xu
    nlinarith only [q,Xu,mul_pos xp Hp]
  have uY : u≤Y := uh.trans (by
    have l := le_mul_of_one_le_right xp.le geo.2.1
    change x≤H N at l
    linarith only [l,Ylo,Hp])
  have Yu : Y≤u^4 := by
    have yTop : Y≤2200*x^2 := by
      rw [pow_one] at al
      have l : lam N≤2*x := by
        change L N≤x at al
        linarith only [geo.2.2.1,al]
      have tH := mul_le_mul_of_nonneg_left l xp.le
      change H N≤x*(2*x) at tH
      nlinarith only [Yhi,tH]
    have pw := pow_le_pow_left₀ xp.le ul 4
    have xSq : (2200:ℝ)*4096^4≤x^2 := by nlinarith only [xHuge,sq_nonneg (x-1)]
    have c := mul_le_mul_of_nonneg_right xSq (sq_nonneg x)
    nlinarith only [pw,c,yTop]
  have xExact : (X:ℝ)=exp (u*Y) := by
    change _=exp ((log (X:ℝ)/Y)*Y)
    rw [div_mul_cancel₀ _ Yp.ne',exp_log (Nat.cast_pos.mpr X0)]
  have pr : X*V≤M^2 := by
    change (M*V/(8*p))*V≤M^2
    have h := Nat.mul_le_mul_right V (Nat.div_le_self (M*V) (8*p))
    have z : M*(V^2)≤M*M := Nat.mul_le_mul_left M g.widthCap
    exact h.trans (by simpa only [pow_two,mul_assoc] using z)
  have psl := log_le_log ps (Nat.cast_le.mpr hpU)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at psl
  have vol : W/5000≤2*log (V:ℝ)-log (p:ℝ) :=
    b.ownVolume.trans (sub_le_sub_left psl _)
  exact ⟨g.fieldLarge,g.widthLarge,e64,room,by omega,pr,Xl,Xu,ul,uh,uY,Yu,xExact,Xlo,vol⟩


theorem widthMargins : ∀ᶠ N : ℕ in atTop,∀j s,Bands N j s →
    mesh N≤sourceWidth N j ∧
    primePrice (sourceWidth N j)≤(sourceWidth N j:ℝ)/(32*mesh N) := by
  obtain ⟨T,large⟩ := eventually_atTop.mp primePriceSmall
  filter_upwards [actualBands,actualGuards,meshRanges,mainRanges,
    workTop.eventually_ge_atTop (max 100000 (500*(log (T+1:ℕ)+1)))] with N bands guards meshInfo main big
  intro j s hs
  let V := sourceWidth N j
  let J : ℝ := mesh N
  let W := workScale N
  have v32 : 32≤V := (guards j s hs).widthLarge
  have vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have jp : 0<J := Nat.cast_pos.mpr ((by decide : 0<2).trans_le meshInfo.1)
  have Wbig : (100000:ℝ)≤W := (le_max_left _ _).trans big
  have Tbig : 500*(log (T+1:ℕ)+1)≤W := (le_max_right _ _).trans big
  have z := (bands j s hs).widthLarge
  have t : (3/5:ℝ)*W≤E (topBits N) := main.1
  have vl : (3/500:ℝ)*W≤log (V:ℝ) := by linarith only [z,t]
  have Tle : T≤V := by
    have q : (0:ℝ)<(T+1:ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have v : log (T+1:ℕ)≤log (V:ℝ) := by linarith only [Tbig,vl,Wbig]
    exact ((Nat.le_succ _).trans (by exact_mod_cast (log_le_log_iff q vp).mp v))
  have vj : (32:ℝ)*J≤(V:ℝ)^(1/4:ℝ) := (log_le_log_iff (mul_pos (by norm_num) jp) (rpow_pos_of_pos vp _)).mp (by
    rw [log_rpow vp,log_mul (by norm_num) jp.ne']
    have jew : log J≤W/10000 := meshInfo.2.1
    linarith only [jew,vl,Wbig,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)])
  have w1 : (1:ℝ)≤V := by exact_mod_cast (show 1≤V by omega)
  have size : mesh N≤V := by
    have r := vj.trans ((rpow_le_rpow_of_exponent_le w1 (by norm_num : (1/4:ℝ)≤1)).trans_eq (rpow_one (V:ℝ)))
    exact Nat.cast_le.mp (show J≤(V:ℝ) by linarith only [r,jp])
  refine ⟨size,(large V Tle).trans ?_⟩
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<32) jp)).mpr
  have r := mul_le_mul_of_nonneg_left vj (rpow_nonneg vp.le (3/4:ℝ))
  rw [←rpow_add vp] at r
  norm_num at r
  exact r

theorem originalPopulation (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀j p,Tagged N j p →
    let M := fieldHeight N
    let V := sourceWidth N j
    let y := rationalCutoff N
    let J := mesh N
    let m := reference y M V p
    let Δ := paidError y M V p
    0<m ∧
    (∀Q∈fieldPrimes M,∀r∈offsets M,¬bad J y M V p Q r →
        m/2≤(points y M V p Q r).card ∧ (points y M V p Q r).card≤(5/2:ℝ)*m ∧
        ∀i∈range J,∀k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)≤262145*m/(J:ℝ)^2) ∧
    badChance J y M V p≤(4+(J:ℝ)^4)*Δ/m^2 ∧
    originalMean M (fun Q r => ((points y M V p Q r).card:ℝ)^2)≤8*m^2+2*Δ ∧
    originalMean M (fun Q r => if bad J y M V p Q r then ((points y M V p Q r).card:ℝ)^2 else 0)≤
      (34+8*(J:ℝ)^4)*Δ ∧
    originalMean M (fun Q r => ∑i∈range J,∑k∈range J,((cellPoints J y M V p Q r i k).card:ℝ)^2)≤
      2*(262144:ℝ)^2*m^2/(J:ℝ)^2+2*Δ := by
  obtain ⟨u₀,valid⟩ := eventually_atTop.mp (populationFromRH rh)
  filter_upwards [ownInputs,widthMargins,meshRanges,primeMargins,
    scaleTop.eventually_ge_atTop (4096*u₀)] with N input width mesh price big
  intro j p hp M V y J m Δ
  obtain ⟨m32,v32,e64,guards,x1,_,_,_,ul,uh,uy,yu,eq,_,_⟩ := input j p hp
  obtain ⟨pp,s,bs,_⟩ := hp
  obtain ⟨jv,vprice⟩ := width j s bs
  have lu : u₀≤ index N j p := by linarith only [ul,big]
  obtain ⟨a,b⟩ := mesh.2.2 (index N j p) ul uh
  exact valid (index N j p) lu (rationalBits N) J M V p
    e64 mesh.1 m32 v32 jv pp guards x1 uy yu eq a b price.2.1 vprice


private theorem widthTagGap : ∀ᶠ N : ℕ in atTop,∀ j p,Tagged N j p →
    log (sourceWidth N j:ℝ)-log (p:ℝ)≤(7/125:ℝ)*E (topBits N) := by
  filter_upwards [levelsApprox,smallTime,windowBounds] with N lev ⟨big,_,B,_⟩ win
  intro j p ⟨_,s,bs,mem⟩
  let E0 : ℝ := topBits N
  let i := route j
  let e := levelBits N i
  let v := boxBits e (baseBits N)
  have e0 : 0≤E0 := Nat.cast_nonneg _
  have eBig : (100000000:ℝ)≤E0 := by dsimp only [E0];exact_mod_cast big
  have l2 : 0<log 2 := log_pos (by norm_num)
  have model : (5001/10000:ℝ)*(MainRoutedSchedule.slope^i+(i:ℝ)/1000000)+2/1000000 ≤xfrac j+7/125 := by
    dsimp only [i]
    fin_cases j <;> norm_num [route,xfrac,MainRoutedSchedule.slope,Matrix.cons_val_succ]
  have upperE : (e:ℝ)≤(MainRoutedSchedule.slope^i+(i:ℝ)/1000000)*E0 := by
    dsimp only [e,E0]
    convert (lev i).2 using 1
    ring
  have natUpper : 10000*v≤5001*e+5099*baseBits N+10000 := by
    dsimp only [v,boxBits]
    omega
  have vU : (10000:ℝ)*v≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by exact_mod_cast natUpper
  have vsmall : (v:ℝ)≤(5001/10000:ℝ)*(e:ℝ)+E0/1000000 := by linarith only [vU,B,eBig]
  have cap := mul_le_mul_of_nonneg_left upperE (by norm_num : (0:ℝ)≤5001/10000)
  have calcModel := mul_le_mul_of_nonneg_right model e0
  have slo := (win j s bs).1
  have circ : (v:ℝ)-((s-1:ℕ):ℝ)≤(7/125:ℝ)*E0 := by
    have ec : ((5001/10000:ℝ)*(MainRoutedSchedule.slope^i+(i:ℝ)/1000000)+2/1000000)*E0
      =(5001/10000:ℝ)*((MainRoutedSchedule.slope^i+(i:ℝ)/1000000)*E0)+2*(E0/1000000) := by ring
    have er : (xfrac j+7/125)*E0=xfrac j*E0+(7/125:ℝ)*E0 := by ring
    rw [ec,er] at calcModel
    linarith only [slo,calcModel,cap,vsmall]
  have lv : log (sourceWidth N j:ℝ)=(v:ℝ)*log 2 := by simp [sourceWidth,FifthHighBoxes.width,log_pow,v,e,i]
  have lp : ((s-1:ℕ):ℝ)*log 2≤log (p:ℝ) := by
    have l := log_le_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide) : 0<(2:ℕ)^(s-1)) : (0:ℝ)<((2^(s-1):ℕ):ℝ))
      (Nat.cast_le.mpr (mem_Ioc.mp mem).1.le)
    simpa only [Nat.cast_pow,Nat.cast_ofNat,log_pow] using l
  rw [lv]
  have a := mul_le_mul_of_nonneg_right circ l2.le
  change _≤(7/125:ℝ)*(E0*log 2)
  nlinarith only [a,lp]

theorem sharpPrefixDensity (rh : RiemannHypothesis) (ε : ℝ) (εp : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ j p,Tagged N j p →
    exp (-((1/2400+ε)*H N))≤SmoothRatios.Ψ (rationalCutoff N) (divided N j p)/(divided N j p:ℝ) := by
  obtain ⟨U,sharp⟩ := FifthSharpDensity.fromIndex rh (1/800) ε (by norm_num) εp
  filter_upwards [sharp,ownInputs,widthTagGap,mainRanges,MainInternalPhysicalScale.bounds,
    scaleTop.eventually_ge_atTop (4096*U),timeTop.eventually_ge_atTop 1,workTop.eventually_ge_atTop 1,
    IntegerInputScales.geometry] with N price input gap main mainFine big H1 W1 geo
  intro j p hp
  obtain ⟨m32,v32,e64,_,X1,_,_,_,ul,_,uy,yu,eq,_,_⟩ := input j p hp
  let M := fieldHeight N
  let V := sourceWidth N j
  let X := divided N j p
  let u := index N j p
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr X1
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le m32)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp.1.pos
  have den : 0<(8:ℝ)*p := mul_pos (by norm_num) pp
  have T : 0<(M:ℝ)*V/(8*p) := div_pos (mul_pos Mp Vp) den
  have Xle : (X:ℝ)≤(M:ℝ)*V/(8*p) := by
    rw [show X=tops M V p from rfl,topsFloor M V p hp.1.pos]
    exact Nat.floor_le T.le
  have Xlog := log_le_log Xp Xle
  rw [log_div (mul_pos Mp Vp).ne' den.ne',log_mul Mp.ne' Vp.ne',
    log_mul (by norm_num) pp.ne'] at Xlog
  have xLo : log (X:ℝ)≤(5/4:ℝ)*workScale N := by
    have a := gap j p hp
    have b : E (topBits N)≤(698/1000:ℝ)*workScale N := mainFine.top
    have c : log (M:ℝ)≤(121/100:ℝ)*workScale N := mainFine.height
    linarith only [a,b,c,Xlog,W1,log_nonneg (by norm_num : (1:ℝ)≤8)]
  have Y : 1000*H N≤log (rationalCutoff N:ℝ) := main.2.2.2.2.2.2.1
  have Yp : 0<log (rationalCutoff N:ℝ) := by linarith only [Y,H1]
  have scaleZ : 0≤rootScale N := rpow_nonneg (zero_le_one.trans geo.1) _
  have bound : u≤(1/800)*rootScale N := (div_le_iff₀ Yp).mpr (by
    have ratio := mul_le_mul_of_nonneg_left Y scaleZ
    change log (X:ℝ)≤(1/800)*rootScale N*log (rationalCutoff N:ℝ)
    change log (X:ℝ)≤5/4*(rootScale N*H N) at xLo
    nlinarith only [ratio,xLo])
  have u0 : U≤u := by linarith only [big,ul]
  have hit := price u (rationalBits N) u0 bound e64 uy yu
  change exp (-(((1/800:ℝ)/3+ε)*H N))≤
    SmoothRatios.Ψ (rationalCutoff N) (exp (u*log (rationalCutoff N:ℝ)))/exp (u*log (rationalCutoff N:ℝ)) at hit
  rw [←eq] at hit
  convert hit using 2
  · ring


theorem referencePrice (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀j p,Tagged N j p →
    let M := fieldHeight N
    let V := sourceWidth N j
    (V:ℝ)^2/p*exp (-((419/1000000)*H N))≤reference (rationalCutoff N) M V p := by
  obtain ⟨u0,valid⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [ownInputs,widthMargins,meshRanges,mainRanges,actualBands,sharpPrefixDensity rh (1/1000000) (by norm_num),
    IntegerInputScales.geometry,scaleTop.eventually_ge_atTop (max 1000000 (4096*u0)),
    timeTop.eventually_ge_atTop 100000000] with N shapes widths meshInfo ranges bands densLog g xBig Hbig
  intro j p tagged M V
  obtain ⟨M32,V32,e64,_,X1,_,_,_,low,_,uy,yu,eq,shift,_⟩ := shapes j p tagged
  obtain ⟨pp,s,bs,pt⟩ := tagged
  let y := rationalCutoff N
  let X := divided N j p
  let u := index N j p
  let A : ℝ := (nums y M V p).card
  let B : ℝ := (dens V).card
  let P := SmoothRatios.Ψ y X
  let m := reference y M V p
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le M32)
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le V32)
  have Vl : 0<log (V:ℝ) := log_pos (by exact_mod_cast ((by decide : 1<32).trans_le V32))
  have Xp : 0<(X:ℝ) := Nat.cast_pos.mpr X1
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast X1)
  have ppos : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have large : u0≤u := by
    have b := (le_max_right _ _).trans xBig
    change 4096*u0≤rootScale N at b
    change rootScale N≤4096*u at low
    linarith only [b,low]
  have ALo : P/8≤A := (valid _ large (rationalBits N) M V p e64 uy yu eq).1
  have J1 : (1:ℝ)≤mesh N := by exact_mod_cast (show 1≤mesh N from (by decide : 1≤2).trans meshInfo.1)
  have priceV : primePrice V≤(V:ℝ)/32 := (widths j s bs).2.trans (div_le_div_of_nonneg_left Vp.le
    (by norm_num : (0:ℝ)<32) (by linarith only [J1] : (32:ℝ)≤32*mesh N))
  have BLo : (V:ℝ)/(8*log (V:ℝ))≤B := denominatorCount rh V32 priceV
  have Ap := (div_pos Pp (by norm_num : (0:ℝ)<8)).trans_le ALo
  have Bp := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le BLo
  have mp : 0<m := div_pos (mul_pos Ap Bp) Mp
  have a := log_le_log (div_pos Pp (by norm_num : (0:ℝ)<8)) ALo
  rw [log_div Pp.ne' (by norm_num)] at a
  have b := log_le_log (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)) BLo
  rw [log_div Vp.ne' (mul_pos (by norm_num : (0:ℝ)<8) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have den := log_le_log (exp_pos _) (densLog j p ⟨pp,s,bs,pt⟩)
  rw [log_exp] at den
  change -((1/2400+1/1000000)*H N)≤log (P/(X:ℝ)) at den
  rw [log_div Pp.ne' Xp.ne'] at den
  change log ((M:ℝ)*(V:ℝ)/(8*p))-log 2≤log (X:ℝ) at shift
  rw [log_div (mul_pos Mp Vp).ne' (mul_pos (by norm_num : (0:ℝ)<8) ppos).ne',
    log_mul Mp.ne' Vp.ne',log_mul (by norm_num) ppos.ne'] at shift
  have logForm : log m=log A+log B-log (M:ℝ) := by
    change log (A*B/(M:ℝ))=_
    rw [log_div (mul_pos Ap Bp).ne' Mp.ne',log_mul Ap.ne' Bp.ne']
  have lv : log (log (V:ℝ))≤lam N := by
    have Vupper := (bands j s bs).widthSmall
    have Eupper : E (topBits N)≤(4/5:ℝ)*workScale N := ranges.2.1
    have d1 : 1≤rootScale N := Real.one_le_rpow g.1 (by norm_num)
    have Wp : 0<workScale N := mul_pos (zero_lt_one.trans_le d1) (by linarith only [Hbig])
    have h : log (V:ℝ)≤(9/20:ℝ)*workScale N := by
      linarith only [Vupper,Eupper,Wp]
    have l := rootIdentity g.1 g.2.1
    have mm := mul_le_mul_of_nonneg_right d1 Wp.le
    rw [l,one_mul] at mm
    exact log_le_log Vl (by linarith only [mm,h,Wp])
  have lH : 1000000*lam N≤H N :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans xBig) (zero_le_one.trans g.2.1)
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have targetpos : 0<(V:ℝ)^2/p*exp (-((419/1000000)*H N)) := mul_pos (div_pos (sq_pos_of_pos Vp) ppos) (exp_pos _)
  apply (log_le_log_iff targetpos mp).mp
  rw [log_mul (div_pos (sq_pos_of_pos Vp) ppos).ne' (exp_pos _).ne',log_exp,
    log_div (sq_pos_of_pos Vp).ne' ppos.ne',log_pow,Nat.cast_ofNat]
  linarith only [a,b,den,shift,logForm,lv,lH,c8,c2,Hbig]

theorem referenceFloor (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀j p,Tagged N j p →
    exp (workScale N/6000)≤reference (rationalCutoff N) (fieldHeight N) (sourceWidth N j) p := by
  filter_upwards [referencePrice rh,ownInputs,scaleTop.eventually_ge_atTop 1000,
    timeTop.eventually_ge_atTop 1] with N price input big H1
  intro j p hp
  let V := sourceWidth N j
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr hp.1.pos
  have Wp : 0<(V:ℝ)^2/p := div_pos (sq_pos_of_pos Vp) pp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,vol⟩ := input j p hp
  have WN : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right big (by linarith only [H1])
  refine le_trans ?_ (price j p hp)
  apply (log_le_log_iff (exp_pos _) (mul_pos Wp (exp_pos _))).mp
  rw [log_exp,log_mul Wp.ne' (exp_pos _).ne',log_exp,log_div (sq_pos_of_pos Vp).ne' pp.ne',log_pow]
  norm_num
  linarith only [vol,WN,H1]


theorem relativeResidual (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀j p,Tagged N j p →
    let y := rationalCutoff N
    let M := fieldHeight N
    let V := sourceWidth N j
    paidError y M V p/(reference y M V p)^2≤exp (-workScale N/12000) := by
  have growth := (tendsto_exp_mul_div_rpow_atTop 2 (1/12000) (by norm_num : (0:ℝ)<1/12000)).comp workTop
  filter_upwards [ownInputs,referenceFloor rh,primeMargins,mainRanges,
    growth.eventually_ge_atTop 32000,workTop.eventually_ge_atTop 1024]
      with N shapes refs price sizes growth Wbig
  intro j p hp y M V
  let X := divided N j p
  let T := X*V
  let m := reference y M V p
  let W := workScale N
  obtain ⟨M32,V32,_,_,X1,TM,_,_,_,_,_,_,_,_,_⟩ := shapes j p hp
  have Tp : 0<T := Nat.mul_pos (by omega) ((by decide : 0<32).trans_le V32)
  have Wp : 0<W := by linarith only [Wbig]
  have mpos : 0<m := (exp_pos _).trans_le (refs j p hp)
  have Mu : log (M:ℝ)≤(5/4:ℝ)*W := sizes.2.2.2.2.2.1
  have Tl : (T.size:ℝ)≤6*W := by
    have sz := logSize Tp
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M:ℝ)^2 by exact_mod_cast TM)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [sz,h,Mu,Wbig]
  have poly : 4224*log (M:ℝ)*(T.size:ℝ)≤32000*W^2 := by
    have t := mul_le_mul Mu Tl (Nat.cast_nonneg _) (by positivity : 0≤(5/4:ℝ)*W)
    nlinarith only [t,sq_nonneg W]
  have eg : 32000*W^2≤exp (W/12000) := by
    change 32000≤exp ((1/12000:ℝ)*W)/W^(2:ℝ) at growth
    rw [rpow_two] at growth
    have o := (le_div_iff₀ (sq_pos_of_pos Wp)).mp growth
    simpa only [div_eq_mul_inv,one_mul,mul_comm W] using o
  have init := relativeErrorFromRH rh M32 mpos price.2.1 TM
  change _≤4224*log (M:ℝ)*(T.size:ℝ)/m at init
  refine init.trans ((div_le_div₀ (by positivity) (poly.trans eg) (exp_pos _) (refs j p hp)).trans_eq ?_)
  rw [←exp_sub]
  congr 1
  ring

#print axioms MainRoutedOwn.relativeResidual
#print axioms MainRoutedOwn.referenceFloor
#print axioms MainRoutedOwn.referencePrice
#print axioms MainRoutedOwn.sharpPrefixDensity
#print axioms MainRoutedOwn.originalPopulation
#print axioms MainRoutedOwn.ownInputs
end MainRoutedOwn
