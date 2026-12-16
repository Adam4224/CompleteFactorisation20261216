module

public import NativeLateMainGeometry
public import MainInternalSharpDensity
public import OriginalScalarShiftTypical

@[expose] public section

/-! Astra 6.2. Retained scalar anchors on every physical late main incoming
route, at the actual dyadic width, root index and child cutoff. -/
noncomputable section
namespace NativeLateMainDenominator

open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming
open NativeLateMainSchedule NativeLateMainIncoming NativeLateMainGeometry
open FifthIncomingNormalization (M y)
open FifthOwnRationalPopulation (mainRanges rootScale scaleTop workScale workTop timeTop floorExpLog)
open FifthHighBoxes (E)
open scoped Classical Topology BigOperators
set_option maxRecDepth 13000
set_option maxHeartbeats 6100000

def outer (k N q h b : ℕ) (slope : ℝ) : ℝ :=
  8*(N.size:ℝ)^11*(sigma k N:ℝ)*h*(b:ℝ)^(mainDegree N-1)*
    ‖EvaluationPlane.row (mainDegree N) slope‖/q

def pointRadius (k N q Q r : ℕ) (v : ℕ×ℕ) : ℝ :=
  outer k N q (FifthSourceUnit.step Q r v).natAbs v.2 ((v.1:ℝ)/v.2)

def edge (k N : ℕ) (i : Fin 5) (q b : ℕ) : ℝ :=
  outer k N q (M N*sourceWidth k N i) b 0

def density (k N : ℕ) (i : Fin 5) (q b : ℕ) : ℝ :=
  FixedContentBand.dens (childExponent k N i) ⌊edge k N i q b⌋₊ 1

def cap (k N : ℕ) (i : Fin 5) (q : ℕ) : ℝ :=
  2*density k N i q (sourceWidth k N i)

def normalizedWeight (k N : ℕ) (i : Fin 5) (q b : ℕ) : ℝ :=
  density k N i q b/cap k N i q

theorem outerLog {k N q h b : ℕ} {t : ℝ}
    (large : 64≤N.size) (hp : 0<h) (bp : 0<b) (qp : 0<q) :
    0<outer k N q h b t ∧
    log (outer k N q h b t)=log 8+11*log (N.size:ℝ)+log (sigma k N:ℝ)+log (h:ℝ)+
      ((mainDegree N-1:ℕ):ℝ)*log (b:ℝ)+log ‖EvaluationPlane.row (mainDegree N) t‖-log (q:ℝ) := by
  have n0 : 0<mainDegree N := ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have t0 : 0<‖EvaluationPlane.row (mainDegree N) t‖ :=
    zero_lt_one.trans_le (FifthHighEndpoint.rowLower n0 t)
  have J : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
  have S : 0<(sigma k N:ℝ) := Nat.cast_pos.mpr (NativeLateMainRootTape.sigmaPos k large)
  have Hf : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have Bf : 0<(b:ℝ) := Nat.cast_pos.mpr bp
  have Qf : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  let u := (8:ℝ)*(N.size:ℝ)^11
  let w := (b:ℝ)^(mainDegree N-1)
  let v := ‖EvaluationPlane.row (mainDegree N) t‖
  have up : 0<u := mul_pos (by norm_num) (pow_pos J _)
  have wp : 0<w := pow_pos Bf _
  change 0<u*(sigma k N:ℝ)*h*w*v/q ∧
    log (u*(sigma k N:ℝ)*h*w*v/q)=_
  refine ⟨div_pos (mul_pos (mul_pos (mul_pos (mul_pos up S) Hf) wp) t0) Qf,?_⟩
  rw [log_div (mul_pos (mul_pos (mul_pos (mul_pos up S) Hf) wp) t0).ne' Qf.ne',
    log_mul (mul_pos (mul_pos (mul_pos up S) Hf) wp).ne' t0.ne',
    log_mul (mul_pos (mul_pos up S) Hf).ne' wp.ne',
    log_mul (mul_pos up S).ne' Hf.ne',log_mul up.ne' S.ne']
  dsimp only [u,w,v]
  rw [log_mul (by norm_num) (pow_pos J 11).ne']
  simp only [log_pow,Nat.cast_ofNat]

theorem width0 {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,log (width k N (topBits N):ℝ)≤(350/1000:ℝ)*workScale N := by
  filter_upwards [NativeLateMainSchedule.actualBands late,MainInternalPhysicalScale.bounds,
    workTop.eventually_ge_atTop 0] with N bands s w
  let c := MainRoutedSchedule.centre N 4
  have h : MainRoutedSchedule.Bands N 4 c := mem_Icc.mpr ⟨Nat.sub_le _ _,Nat.le_add_right _ _⟩
  have a := (bands 4 c h).widthSmall
  change log (width k N (topBits N):ℝ)≤(501/1000:ℝ)*E (topBits N) at a
  have b : E (topBits N)≤(698/1000:ℝ)*workScale N := s.top
  linarith only [a,b,w]

theorem outerRange {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀ (i : Fin 5) (q h b : ℕ) (t : ℝ),
      0<q → q≤childCeiling k N i → 0<h → h≤M N*sourceWidth k N i →
      (sourceWidth k N i:ℝ)/2≤b → b≤sourceWidth k N i → 0≤t → t≤1 →
      let X := outer k N q h b t
      let Y := E (childExponent k N i)
      0<X ∧ (rootScale N/4)*Y≤log X ∧ log X≤2*rootScale N*Y := by
  filter_upwards [NativeLateMainGeometry.actual late,width0 late,MainInternalPhysicalScale.bounds,
    scaleTop.eventually_ge_atTop 1000000,workTop.eventually_ge_atTop 1000000,
    InputDegreeScale.sizeTop.eventually_ge_atTop 64] with N levels W0 phys aBig Wbig large
  intro i q h b t qp qc hp hU bL bU t0 t1 X Y
  let V := sourceWidth k N i
  let Dg : ℝ := mainDegree N
  let a := rootScale N
  let W := workScale N
  have vd : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have q0 : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have b0 : 0<(b:ℝ) := (half_pos vd).trans_le bL
  have h0 : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have wp : 0<W := by dsimp only [W];linarith only [Wbig]
  have yLarge : W/200≤Y := (levels i).childLarge
  have ySmall : Y≤W := (levels i).childSmall
  have y100 : 100≤Y := by dsimp only [W] at yLarge;linarith only [yLarge,Wbig]
  have y0 : 0≤Y := (by norm_num : (0:ℝ)≤100).trans y100
  have sL : (6/5:ℝ)*Y≤log (V:ℝ) := (levels i).widthLower
  have sU : log (V:ℝ)≤(123/100:ℝ)*Y := (levels i).widthUpper
  have qL : log (q:ℝ)≤Y := by
    have b := log_le_log q0 (Nat.cast_le.mpr qc)
    simpa only [Y,childCeiling,childExponent,E,Nat.cast_pow,Nat.cast_ofNat,log_pow] using b
  have hM : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun eq=>by rw [eq,zero_mul] at hU;omega))
  have hL : log (h:ℝ)≤log (M N:ℝ)+log (V:ℝ) := by
    have u := log_le_log h0 (Nat.cast_le.mpr hU)
    rwa [Nat.cast_mul,log_mul hM.ne' vd.ne'] at u
  have log2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bLogL : log (V:ℝ)-1≤log (b:ℝ) := by
    have z := log_le_log (half_pos vd) bL
    rw [log_div vd.ne' (by norm_num)] at z
    linarith only [z,log2]
  have bLogU : log (b:ℝ)≤log (V:ℝ) := log_le_log b0 (Nat.cast_le.mpr bU)
  obtain ⟨xp,logX⟩ := outerLog (k:=k) large hp (Nat.cast_pos.mp b0) qp
  have j0 : 0<(N.size:ℝ) := Nat.cast_pos.mpr ((by decide : 0<64).trans_le large)
  have sp : (0:ℝ)<sigma k N := Nat.cast_pos.mpr (NativeLateMainRootTape.sigmaPos k large)
  have WL : 0<(width k N (topBits N):ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have sigLog : log (sigma k N:ℝ)=2*log (width k N (topBits N):ℝ)+10*log (N.size:ℝ) := by
    simp only [sigma,Nat.cast_mul,Nat.cast_pow,log_mul (pow_pos WL _).ne' (pow_pos j0 _).ne',log_pow,Nat.cast_ofNat]
  have dpos : 0<mainDegree N := ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have dCast : ((mainDegree N-1:ℕ):ℝ)=Dg-1 := by rw [Nat.cast_sub (Nat.one_le_of_lt dpos),Nat.cast_one]
  have rowL := FifthHighEndpoint.rowLower dpos t
  have rowU := FifthHighEndpoint.rowUpper dpos t0 t1
  have rPos : 0<‖EvaluationPlane.row (mainDegree N) t‖ := zero_lt_one.trans_le rowL
  have rowLogU : log ‖EvaluationPlane.row (mainDegree N) t‖≤log Dg := log_le_log rPos rowU
  have ov := phys.overhead
  change log 8+21*log (N.size:ℝ)+log Dg+Dg*log 2≤(2/1000:ℝ)*W at ov
  have pos := mul_nonneg (Nat.cast_nonneg (mainDegree N)) (log_nonneg (by norm_num : (1:ℝ)≤2))
  have ovU : log 8+21*log (N.size:ℝ)+log Dg≤(2/1000:ℝ)*W := by change 0≤Dg*log 2 at pos;linarith only [ov,pos]
  have d0 : 0≤Dg := Nat.cast_nonneg _
  have d1 : 1≤Dg := Nat.one_le_cast.mpr dpos
  have dBig : 10000≤Dg := by dsimp only [Dg,a];linarith only [phys.degreeLow,aBig]
  have a0 : 0≤a := by dsimp only [a];linarith only [aBig]
  have eMul : 5000*Y≤Dg*Y := mul_le_mul_of_nonneg_right (by linarith only [dBig]) y0
  have hU' : log (M N:ℝ)≤(121/100:ℝ)*W := phys.height
  have castN : 1≤N.size := ((by decide : 1≤64).trans large)
  have logXL : (Dg-1)*((6/5:ℝ)*Y-1)-Y≤log X := by
    have hh := mul_le_mul_of_nonneg_left (show (6/5:ℝ)*Y-1≤log (b:ℝ) by linarith only [sL,bLogL])
      (sub_nonneg.mpr d1)
    change log (outer k N q h b t)=_ at logX
    rw [dCast] at logX
    have all : 0≤log (8:ℝ)+11*log (N.size:ℝ)+log (sigma k N:ℝ)+log (h:ℝ)+
        log ‖EvaluationPlane.row (mainDegree N) t‖ := by
      have a1 := log_nonneg (Nat.one_le_cast.mpr castN)
      have a2 := log_nonneg (Nat.one_le_cast.mpr (Nat.cast_pos.mp sp))
      have a3 := log_nonneg (Nat.one_le_cast.mpr hp)
      have a4 := log_nonneg rowL
      linarith only [a1,a2,a3,a4,log_nonneg (by norm_num : (1:ℝ)≤8)]
    dsimp only [X]
    linarith only [all,hh,qL,logX]
  have logXU : log X≤3*W+(123/100:ℝ)*Dg*Y := by
    have lh := hL.trans (add_le_add hU' sU)
    have bs := mul_le_mul_of_nonneg_left (bLogU.trans sU) (sub_nonneg.mpr d1)
    have bg := log_natCast_nonneg q
    rw [dCast,sigLog] at logX
    change log (outer k N q h b t)≤_
    have h0 : log (width k N (topBits N):ℝ)≤(350/1000:ℝ)*W := W0
    have a : (Dg-1)*((123/100:ℝ)*Y)=(123/100:ℝ)*Dg*Y-(123/100:ℝ)*Y := by ring
    rw [a] at bs
    linarith only [logX,lh,bs,bg,ovU,h0,rowLogU,wp]
  have xLow : Dg*Y/2≤log X := by
    have b := mul_le_mul_of_nonneg_right y100 (by linarith only [d1] : 0≤Dg-1)
    nlinarith only [b,logXL,eMul,y100,dBig,y0]
  have xHi : log X≤(3/2:ℝ)*Dg*Y := by
    nlinarith only [logXU,eMul,yLarge,mul_nonneg d0 y0]
  have down := mul_le_mul_of_nonneg_right phys.degreeLow y0
  have up := mul_le_mul_of_nonneg_right phys.degreeHigh y0
  change (8299/10000:ℝ)*a*Y≤Dg*Y at down
  change Dg*Y≤(8301/10000:ℝ)*a*Y at up
  exact ⟨xp,by linarith only [xLow,down,mul_nonneg a0 y0],
    by linarith only [xHi,up,mul_nonneg a0 y0]⟩

private theorem sharpIndexDensity (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,∀(e X : ℕ) (u : ℝ),64≤e → 0<X → rootScale N≤10*u → u≤2*rootScale N →
    (24/25:ℝ)*H N≤log ((2^e:ℕ):ℝ) → log ((2^e:ℕ):ℝ)≤workScale N →
    (X:ℝ)=exp (u*log ((2^e:ℕ):ℝ)) →
    exp (-(799/1000:ℝ)*H N)≤SmoothRatios.Ψ (2^e) X/X := by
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
    linarith only [lu,la,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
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
  change -(799/1000:ℝ)*(a*lam N)≤_
  nlinarith only [cost,upper,er,mul_pos ap (zero_lt_one.trans_le g.2.1)]

theorem dividedAnchors {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀(i : Fin 5) (q h b p : ℕ) (t l : ℝ),
    0<q → q≤childCeiling k N i → 0<h → h≤M N*sourceWidth k N i →
    (sourceWidth k N i:ℝ)/2≤b → b≤sourceWidth k N i → 0≤t → t≤1 →
    0<p → p≤sourceCeiling k N i →
    let X := outer k N q h b t
    let z := ⌊l⌋₊
    X/(2*(((2^childExponent k N i:ℕ):ℝ)^C))≤l → l≤X →
    let u := FixedContentBand.index (childExponent k N i) z p
    0<z ∧ p≤z ∧ rootScale N≤10*u ∧ u≤2*rootScale N ∧
    exp (-(4/5:ℝ)*H N)≤FixedContentBand.dens (childExponent k N i) z p := by
  filter_upwards [outerRange late,NativeLateMainGeometry.actual late,sharpIndexDensity rh,
    scaleTop.eventually_ge_atTop (max 200 (1000*(C+10))),
    timeTop.eventually_ge_atTop 1000] with N outs scale density aBig hBig
  intro i q h b p t l qp qY hp hV bL bU t0 t1 pp pY X z lo hi u
  let e' := childExponent k N i
  let Y := E e'
  let a := rootScale N
  let v : ℝ := (z:ℝ)/p
  let s : ℕ := ⌊v⌋₊
  obtain ⟨Xp,XL,XU⟩ := outs i q h b t qp qY hp hV bL bU t0 t1
  have yw : workScale N/200≤Y := (scale i).childLarge
  have YU : Y≤workScale N := (scale i).childSmall
  have a200 : (200:ℝ)≤a := (le_max_left _ _).trans aBig
  have HH : 200*H N≤workScale N := mul_le_mul_of_nonneg_right a200 (by linarith only [hBig])
  have YL : (24/25:ℝ)*H N≤Y := by linarith only [yw,HH,hBig]
  have Y1 : 1≤Y := by
    change (24/25:ℝ)*H N≤Y at YL
    linarith only [YL,hBig]
  have Yp := zero_lt_one.trans_le Y1
  have yEq : log ((2^e':ℕ):ℝ)=Y := by simp [Y,E,log_pow]
  have yp : 0<(((2^e':ℕ):ℝ)) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have lp : 0<l := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))).trans_le lo
  have lLog := log_le_log (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))) lo
  rw [log_div Xp.ne' (mul_pos (by norm_num) (rpow_pos_of_pos yp C)).ne',
    log_mul (by norm_num) (rpow_pos_of_pos yp C).ne',log_rpow yp,yEq] at lLog
  change log X-(log 2+C*Y)≤log l at lLog
  change (a/4)*Y≤log X at XL
  change log X≤2*a*Y at XU
  have aC : 1000*(C+10)≤a := (le_max_right _ _).trans aBig
  have aC' : 20*(C+10)≤a := by linarith only [C0,aC]
  have kY := mul_le_mul_of_nonneg_right aC' Yp.le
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
  have pLog : log (p:ℝ)≤3*Y := by
    have z := log_le_log pr (Nat.cast_le.mpr pY)
    rw [show sourceCeiling k N i=2^sourceExponent k N i from rfl,Nat.cast_pow,Nat.cast_ofNat,log_pow] at z
    exact z.trans (scale i).parentRatio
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
  have vlogU : log v≤2*a*Y := by
    linarith only [XU,zx,vLog,log_natCast_nonneg p]
  have les := log_le_log sr (Nat.floor_le vp.le)
  have high : log (s:ℝ)≤2*a*Y := les.trans vlogU
  have su : 0<s := Nat.cast_pos.mp sr
  have zx' : 0<z := Nat.cast_pos.mp zr
  have bit : 64≤e' := by
    have lr : Y=(e':ℝ)*log 2 := rfl
    have u := mul_le_mul_of_nonneg_left log2 (Nat.cast_nonneg e')
    exact_mod_cast (show (64:ℝ)≤e' by linarith only [lr,u,YL,hBig])
  let u' := log (s:ℝ)/Y
  have id : u'*Y=log (s:ℝ) := div_mul_cancel₀ _ Yp.ne'
  have lower : a≤10*u' := le_of_mul_le_mul_right (by linarith only [id,low,mul_assoc (10:ℝ) u' Y]) Yp
  have upper : u'≤2*a := le_of_mul_le_mul_right (by linarith only [id,high]) Yp
  have word : (s:ℝ)=exp (u'*log (((2^e':ℕ):ℝ))) := by
    rw [yEq]
    rw [id,exp_log sr]
  have source := density e' s u' bit su lower upper (yEq.symm ▸ YL) (yEq.symm ▸ YU) word
  have floors : SmoothRatios.Ψ (2^e') s=SmoothRatios.Ψ (2^e') v := by simp [SmoothRatios.Ψ,s]
  rw [floors] at source
  have densityV : exp (-(799/1000:ℝ)*H N)/2≤SmoothRatios.Ψ (2^e') v/v := by
    have b := mul_le_mul_of_nonneg_left sHalf (exp_pos (-(799/1000:ℝ)*H N)).le
    exact (le_div_iff₀ vp).mpr (by linarith only [b,(le_div_iff₀ sr).mp source])
  have loss : exp (-(4/5:ℝ)*H N)≤exp (-(799/1000:ℝ)*H N)/2 := by
    rw [←exp_log (by norm_num : (0:ℝ)<2),←exp_sub,exp_le_exp]
    linarith only [log2,hBig]
  have ueq : u*Y=log v := by
    change log v/log ((2^e':ℕ):ℝ)*Y=log v
    rw [yEq,div_mul_cancel₀ _ Yp.ne']
  have few : p≤z := Nat.cast_le.mp ((one_le_div pr).mp (v2.trans' (by norm_num : (1:ℝ)≤2)))
  refine ⟨zx',few,?_,?_,loss.trans densityV⟩
  · have between : u'≤u := le_of_mul_le_mul_right (by linarith only [id,ueq,les]) Yp
    exact lower.trans (mul_le_mul_of_nonneg_left between (by norm_num : (0:ℝ)≤10))
  · exact le_of_mul_le_mul_right (by linarith only [ueq,vlogU]) Yp

end NativeLateMainDenominator
