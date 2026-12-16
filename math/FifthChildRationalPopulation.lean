module

public import FifthOwnRationalPopulation
public import ShortDescent

@[expose] public section

/-! Astra 6.2. The first child octave's untagged rational population. -/
noncomputable section
namespace FifthChildRationalPopulation
set_option maxRecDepth 1024
open Filter Real Finset FifthIncoming FifthWindowCase IntegerInputScales
open FifthOwnRationalPopulation
open scoped Classical BigOperators Topology

abbrev Height := fieldHeight
abbrev Width := childV
abbrev Cutoff := rationalCutoff
abbrev Octave (N : ℕ) := InOctave (childY N)
def X (N : ℕ) := numeratorEnd (Height N) (Width N)
def U (N : ℕ) := log (X N:ℝ)/log (Cutoff N:ℝ)
def m (N q : ℕ) := childReference q (Cutoff N) (Height N) (Width N)
def Price (N q : ℕ) := failureBound q (Cutoff N) (Height N) (Width N)
def IsDeficient (N q Q r : ℕ) (s : ZMod q) := deficient q (Cutoff N) (Height N) (Width N) Q r s

theorem numeratorSet {q y M V : ℕ} (qp : q.Prime) (yq : y<q) :
    childNumerators q y M V=nums y M V 1 := by
  ext n
  simp only [childNumerators,nums,tagNumerators,mul_one,SmoothDenominatorMarginal.numerators,mem_filter]
  constructor
  · rintro ⟨h,s,_⟩; exact ⟨h,s,by simp⟩
  · rintro ⟨h,s,_⟩
    refine ⟨h,s,Nat.Coprime.symm (qp.coprime_iff_not_dvd.mpr ?_)⟩
    intro d
    have qy := Nat.mem_smoothNumbers'.mp s q qp d
    omega

theorem denominatorSet {q V : ℕ} (qp : q.Prime) (Vq : V<q) : childDenominatorsAt q V=FifthOwnRationalPopulation.dens V := by
  unfold childDenominatorsAt FifthOwnRationalPopulation.dens
  apply filter_true_of_mem
  intro b hb
  exact primeCoprime (denominatorData hb).1 qp ((denominatorLe hb).trans_lt Vq)

theorem octData {N : ℕ} (q : Octave N) : q.val.Prime ∧ childY N/2<q.val ∧ q.val≤childY N := by
  obtain ⟨h,p⟩ := mem_filter.mp q.property
  exact ⟨p,(mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩

set_option maxHeartbeats 900000 in
theorem childExponent : ∀ᶠ N : ℕ in atTop,
    workScale N/64≤log (childY N:ℝ) ∧ log (childY N:ℝ)≤workScale N/3 ∧
    log (childY N:ℝ)/2≤log (Width N:ℝ) ∧ log (Width N:ℝ)≤(3/5:ℝ)*log (childY N:ℝ) := by
  have tUp := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<84/100))
  filter_upwards [ShortDescent.firstRange,mainRanges,tUp,scaleTop.eventually_ge_atTop 10000,
    workTop.eventually_ge_atTop 1024,timeTop.eventually_ge_atTop 1] with N range main tu scale large h1
  let W := workScale N
  let E := log (childY N:ℝ)
  let B := (baseBits N:ℝ)*log 2
  let t := (timeBits N:ℝ)*log 2
  let e := (firstBits N:ℝ)
  have h0 : 0<H N := by linarith only [h1]
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l2h : log 2≤1 := by have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [a]
  have E0 : 0≤E := log_natCast_nonneg _
  have ein : E=e*log 2 := by simp [E,e,childY,log_pow]
  have ELo : W/64≤E := by simpa [W,E,ShortDescent.work,ShortDescent.smoothLog,ShortDescent.scale,workScale,rootScale,childY,log_pow] using range.1
  have wp : 10000*H N≤W := mul_le_mul_of_nonneg_right scale h0.le
  have tBound : t≤(84/100:ℝ)*H N := by
    have h : t/H N<(84/100:ℝ) := by simpa [t,timeBits,mainDegree] using tu
    exact ((div_lt_iff₀ h0).mp h).le
  have t0 : 0≤t := by dsimp only [t];positivity
  have bBound : B≤2*H N := by
    have a := Nat.ceil_lt_add_one (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)
    change (baseBits N:ℝ)<_ at a
    have b := mul_le_mul_of_nonneg_right a.le l2.le
    dsimp only [B,t] at *
    linarith only [b,tBound,l2h,h1]
  have θ : (61/50:ℝ)≤thetaTop N := by unfold thetaTop;split <;> norm_num
  have i0 : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have i3 : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
  let f := ((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/thetaTop N
  have fp : 0≤f := by dsimp only [f]; positivity
  have ceil := (Nat.ceil_lt_add_one fp).le
  have capceil := mul_le_mul_of_nonneg_right ceil l2.le
  have ff : f*log 2=((5001/10000:ℝ)*((topBits N:ℝ)*log 2)+(5099/10000:ℝ)*B+FifthWindowCase.interior*t)/thetaTop N := by
    dsimp only [f,B,t];ring
  rw [add_mul,one_mul,ff] at capceil
  have fb : ((5001/10000:ℝ)*((topBits N:ℝ)*log 2)+(5099/10000:ℝ)*B+FifthWindowCase.interior*t)/thetaTop N≤W/3-1 := by
    exact ((div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<61/50) θ)).trans (by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<61/50)]
      have tcap := mul_le_mul_of_nonneg_right i3 t0
      linarith only [tcap,tBound,bBound,main.2.1,wp,large,h1])
  have EHi : E≤W/3 := by
    rw [ein]
    change ((max (baseBits N) ⌈f⌉₊:ℕ):ℝ)*log 2≤W/3
    rw [Nat.cast_max,max_mul_of_nonneg _ _ l2.le]
    apply max_le
    · change B≤W/3;linarith only [bBound,wp,h1]
    · linarith only [capceil,fb,l2h]
  have widthLog : log (Width N:ℝ)=(boxBits (firstBits N) (baseBits N):ℝ)*log 2 := by simp [Width,childV,log_pow]
  have wl : (5001:ℝ)*e≤10000*(boxBits (firstBits N) (baseBits N):ℝ) := by dsimp only [e];exact_mod_cast widthMargin (firstBits N) (baseBits N)
  have wu : (10000:ℝ)*boxBits (firstBits N) (baseBits N)≤5001*e+5099*baseBits N+10000 := by
    dsimp only [e]
    exact_mod_cast (show 10000*boxBits (firstBits N) (baseBits N)≤5001*firstBits N+5099*baseBits N+10000 by unfold boxBits;omega)
  have wl' := mul_le_mul_of_nonneg_right wl l2.le
  have wu' := mul_le_mul_of_nonneg_right wu l2.le
  change _≤_ at wl' wu'
  refine ⟨ELo,EHi,?_,?_⟩
  · nlinarith only [ein,widthLog,wl',E0]
  · dsimp only [B] at bBound
    nlinarith only [ein,widthLog,wu',bBound,l2h,ELo,wp,h1]

structure Arithmetic (N q : ℕ) : Prop where
  heightLarge : 32≤Height N
  widthLarge : 32≤Width N
  cutoffBits : 64≤rationalBits N
  widthGuard : Width N<q
  cutoffGuard : Cutoff N<q
  modulusGuard : q≤3*Height N/4
  numeratorPositive : 1≤X N
  productGuard : productEnd (Height N) (Width N)≤(Height N)^2
  pointSupply : workScale N/320000≤2*log (Width N:ℝ)-log (q:ℝ)
  rootUpper : log (q:ℝ)≤workScale N/3
  numeratorLower : (9/10:ℝ)*workScale N≤log (X N:ℝ)
  indexLower : rootScale N≤4096*U N
  indexUpper : U N≤rootScale N
  saddleLower : U N≤log (Cutoff N:ℝ)
  saddleUpper : log (Cutoff N:ℝ)≤(U N)^4
  exactExponent : (X N:ℝ)=exp (U N*log (Cutoff N:ℝ))
  integerFloorLoss : log (Height N:ℝ)+log (Width N:ℝ)-log 8-log 2≤log (X N:ℝ)

set_option maxHeartbeats 900000 in
theorem arithmetic : ∀ᶠ N : ℕ in atTop,∀q : Octave N,Arithmetic N q.val := by
  filter_upwards [childExponent,mainRanges,geometry,IntegerInputScales.powers 1,
    scaleTop.eventually_ge_atTop (max 10000000 (2200*(4096:ℝ)^4)),workTop.eventually_ge_atTop 10000,
    timeTop.eventually_ge_atTop 1] with N ex main g Lx xx ww hh
  intro q
  let Y := childY N
  let E := log (Y:ℝ)
  let M := Height N
  let V := Width N
  let y := Cutoff N
  let L := log (y:ℝ)
  let W := workScale N
  let x := rootScale N
  let u := U N
  have xBig : 10000000≤x := (le_max_left _ _).trans xx
  have xHuge : 2200*(4096:ℝ)^4≤x := (le_max_right _ _).trans xx
  have xp : 0<x := by linarith only [xBig]
  have Wp : 0<W := by linarith only [ww]
  have Hp : 0<H N := by linarith only [hh]
  have wH : 10000000*H N≤W := mul_le_mul_of_nonneg_right xBig Hp.le
  have Wbig : (10000:ℝ)≤W := ww
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l2h : log 2≤1 := by have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2);linarith only [a]
  have ELo : W/64≤E := ex.1
  have EHi : E≤W/3 := ex.2.1
  have VLo : E/2≤log (V:ℝ) := ex.2.2.1
  have VHi : log (V:ℝ)≤(3/5:ℝ)*E := ex.2.2.2
  have MLo : W≤log (M:ℝ) := main.2.2.2.2.1
  have MHi : log (M:ℝ)≤(5/4:ℝ)*W := main.2.2.2.2.2.1
  have LLo : 1000*H N≤L := main.2.2.2.2.2.2.1
  have LHi : L≤1100*H N := main.2.2.2.2.2.2.2
  have Lp : 0<L := (mul_pos (by norm_num) Hp).trans_le LLo
  have Yp : 0<(Y:ℝ) := by dsimp only [Y,childY];positivity
  have Vp : 0<(V:ℝ) := by dsimp only [V,Width,childV];positivity
  have yp : 0<(y:ℝ) := by dsimp only [y,Cutoff,rationalCutoff];positivity
  have Mp : 0<(M:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h => by
    rw [h,Nat.cast_zero,log_zero] at MLo
    linarith only [MLo,Wp]))
  have M32 : 32≤M := natLeOfLog (by linarith only [MLo,Wbig] : (32:ℝ)≤log (M:ℝ))
  have V32 : 32≤V := natLeOfLog (by linarith only [VLo,ELo,Wbig] : (32:ℝ)≤log (V:ℝ))
  have e64 : 64≤rationalBits N := by
    have t : L=(rationalBits N:ℝ)*log 2 := by simp [L,y,Cutoff,rationalCutoff,log_pow]
    have g := mul_le_mul_of_nonneg_left l2h (Nat.cast_nonneg (rationalBits N))
    exact_mod_cast (show (64:ℝ)≤rationalBits N by linarith only [t,g,LLo,hh])
  obtain ⟨qp,qlo,qhi⟩ := octData q
  have qpos : 0<(q.val:ℝ) := Nat.cast_pos.mpr qp.pos
  have qLogLo : E-log 2≤log (q.val:ℝ) := by
    have h : (Y:ℝ)≤2*(q.val:ℝ) := by
      change Y/2<q.val at qlo
      exact_mod_cast (show Y≤2*q.val by omega)
    have a := log_le_log Yp h
    rw [log_mul (by norm_num) qpos.ne'] at a
    linarith only [a]
  have qLogHi : log (q.val:ℝ)≤E := log_le_log qpos (Nat.cast_le.mpr qhi)
  have qUpper : log (q.val:ℝ)≤W/3 := qLogHi.trans EHi
  have Vq : V<q.val := by
    have s : log (V:ℝ)<log (q.val:ℝ) := by linarith only [VHi,ELo,Wbig,qLogLo,l2h]
    exact Nat.cast_lt.mp ((log_lt_log_iff Vp qpos).mp s)
  have yq : y<q.val := by
    have s : log (y:ℝ)<log (q.val:ℝ) := by
      change L<log (q.val:ℝ)
      linarith only [LHi,wH,ELo,qLogLo,l2h,Wbig,Hp]
    exact Nat.cast_lt.mp ((log_lt_log_iff yp qpos).mp s)
  have short : q.val≤3*M/4 := by
    have l : log (q.val:ℝ)≤log ((M:ℝ)/2) := by
      rw [log_div Mp.ne' (by norm_num)]
      linarith only [qUpper,MLo,Wbig,l2h]
    have r := (log_le_log_iff qpos (div_pos Mp (by norm_num : (0:ℝ)<2))).mp l
    have t : q.val*2≤M := by exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mp r
    omega
  have V2 : V^2≤M := by
    have h : log ((V:ℝ)^2)≤log (M:ℝ) := by rw [log_pow,Nat.cast_ofNat]; linarith only [VHi,EHi,MLo,Wp]
    exact_mod_cast (log_le_log_iff (pow_pos Vp 2) Mp).mp h
  have product : productEnd (Height N) (Width N)≤(Height N)^2 := calc
    _ ≤ (M*V)*V := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    _ = M*V^2 := by ring
    _ ≤ M^2 := by simpa only [sq] using Nat.mul_le_mul_left M V2
  have eLog : E=(firstBits N:ℝ)*log 2 := by simp [E,Y,childY,log_pow]
  have vLog : log (V:ℝ)=(boxBits (firstBits N) (baseBits N):ℝ)*log 2 := by simp [V,Width,childV,log_pow]
  have wl : (5001:ℝ)*firstBits N≤10000*(boxBits (firstBits N) (baseBits N):ℝ) := by
    exact_mod_cast widthMargin (firstBits N) (baseBits N)
  have supply : W/320000≤2*log (V:ℝ)-log (q.val:ℝ) := by
    have h := mul_le_mul_of_nonneg_right wl l2.le
    nlinarith only [h,eLog,vLog,qLogHi,ELo]
  let t := log ((M:ℝ)*V/8)
  have tId : t=log (M:ℝ)+log (V:ℝ)-log 8 := by
    dsimp only [t];rw [log_div (mul_pos Mp Vp).ne' (by norm_num),log_mul Mp.ne' Vp.ne']
  have l8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have l8z := log_nonneg (by norm_num : (1:ℝ)≤8)
  have tLo : (19/20:ℝ)*W≤t := by linarith only [tId,MLo,VLo,ELo,Wbig,l8]
  have tHi : t≤2*W := by linarith only [tId,MHi,VHi,EHi,Wp,l8z]
  have floor : X N=⌊exp t⌋₊ := by
    have h := topsFloor M V 1 (by decide)
    rw [show exp t=(M:ℝ)*V/8 from exp_log (div_pos (mul_pos Mp Vp) (by norm_num))]
    simpa [X,numeratorEnd,tops,M,V] using h
  obtain ⟨X0,Xlo,Xhi⟩ := floorExpLog (show log 2≤t by linarith only [tLo,Wbig,l2h])
  rw [←floor] at X0 Xlo Xhi
  have Xl : (9/10:ℝ)*W≤log (X N:ℝ) := by linarith only [Xlo,tLo,Wbig,l2h]
  have Xu : log (X N:ℝ)≤2*W := Xhi.trans tHi
  have ul : x≤4096*u := by
    change x≤4096*(log (X N:ℝ)/L)
    rw [←mul_div_assoc,le_div_iff₀ Lp]
    have b := mul_le_mul_of_nonneg_left LHi xp.le
    change (9/10:ℝ)*(x*H N)≤log (X N:ℝ) at Xl
    nlinarith only [b,Xl,mul_pos xp Hp]
  have uh : u≤x := by
    change log (X N:ℝ)/L≤x
    apply (div_le_iff₀ Lp).mpr
    have h := mul_le_mul_of_nonneg_left LLo xp.le
    change log (X N:ℝ)≤2*(x*H N) at Xu
    nlinarith only [h,Xu,mul_pos xp Hp]
  have uL : u≤L := uh.trans (by
    have h := le_mul_of_one_le_right xp.le g.2.1
    change x≤H N at h
    linarith only [h,LLo,Hp])
  have L4 : L≤u^4 := by
    rw [pow_one] at Lx
    change IntegerInputScales.L N≤x at Lx
    have lam : lam N≤2*x := by linarith only [g.2.2.1,Lx]
    have h := mul_le_mul_of_nonneg_left lam xp.le
    change H N≤x*(2*x) at h
    have p := pow_le_pow_left₀ xp.le ul 4
    have sq : (2200:ℝ)*4096^4≤x^2 := xHuge.trans (by nlinarith only [xBig,sq_nonneg (x-1)])
    have b := mul_le_mul_of_nonneg_right sq (sq_nonneg x)
    nlinarith only [h,p,b,LHi]
  have exactX : (X N:ℝ)=exp (u*L) := by
    change _=exp ((log (X N:ℝ)/L)*L)
    rw [div_mul_cancel₀ _ Lp.ne',exp_log (Nat.cast_pos.mpr X0)]
  exact ⟨M32,V32,e64,Vq,yq,short,X0,product,supply,qUpper,Xl,ul,uh,uL,L4,exactX,by rwa [←tId]⟩

theorem widthTop : Tendsto Width atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [childExponent,workTop.eventually_ge_atTop (128*(b:ℝ))] with N h w
  exact natLeOfLog (show (b:ℝ)≤log (Width N:ℝ) by linarith only [h.1,h.2.2.1,w])

theorem primeMargins : ∀ᶠ N : ℕ in atTop,
    32≤Width N ∧ primePrice (Width N)≤(Width N:ℝ)/32 ∧
    primePrice (Height N)≤(Height N:ℝ)/32 := by
  filter_upwards [widthTop.eventually_ge_atTop 32,widthTop.eventually primePriceSmall,
    FifthOwnRationalPopulation.primeMargins,childExponent,workTop.eventually_ge_atTop 20000] with N large price h ex w
  have Vp : 0<(Width N:ℝ) := by exact_mod_cast (show 0<Width N by omega)
  have log32 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)
  have r : (32:ℝ)≤(Width N:ℝ)^(1/4:ℝ) := (log_le_log_iff (by norm_num) (rpow_pos_of_pos Vp _)).mp (by
    rw [log_rpow Vp]
    linarith only [log32,w,ex.1,ex.2.2.1])
  refine ⟨large,price.trans ?_,h.2.1⟩
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<32)).mpr
  have p := mul_le_mul_of_nonneg_left r (rpow_nonneg Vp.le (3/4:ℝ))
  rw [←rpow_add Vp] at p
  norm_num at p
  exact p

set_option maxHeartbeats 900000 in
theorem countsFromRH (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Octave N,
    let A : ℝ := (childNumerators q.val (Cutoff N) (Height N) (Width N)).card
    let B : ℝ := (childDenominatorsAt q.val (Width N)).card
    (X N:ℝ)*exp (-3*H N)/8≤A ∧ (Width N:ℝ)/(8*log (Width N:ℝ))≤B := by
  obtain ⟨u0,base⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  obtain ⟨u1,interval⟩ := eventually_atTop.mp (numeratorFromRH rh)
  filter_upwards [arithmetic,primeMargins,geometry,scaleTop.eventually_ge_atTop (max (max 4400 (4096*u0)) (4096*u1)),
    lamTop.eventually_ge_atTop 530,timeTop.eventually_ge_atTop 1] with N geom pm g aBig lamBig H1
  intro q A B
  have h := geom q
  let u := U N
  let x := rootScale N
  let P := SmoothRatios.Ψ (Cutoff N) (X N)
  have big : (4400:ℝ)≤x := (le_max_left _ _).trans ((le_max_left _ _).trans aBig)
  have lo : x≤4096*u := h.indexLower
  have xp : 0<x := by linarith only [big]
  have up : 0<u := pos_of_mul_pos_right (xp.trans_le lo) (by norm_num : (0:ℝ)≤4096)
  have Xp : 0<(X N:ℝ) := by exact_mod_cast (show 0<X N from h.numeratorPositive)
  have Pp : 0<P := SmoothRatios.positive (by exact_mod_cast h.numeratorPositive)
  have u0le : u0≤u := by
    have r := (le_max_right _ _).trans ((le_max_left _ _).trans aBig)
    change 4096*u0≤x at r
    linarith only [r,lo]
  have u1le : u1≤u := by
    have r := (le_max_right _ _).trans aBig
    change 4096*u1≤x at r
    linarith only [r,lo]
  have Lpos : 0<TiltedPrimeBand.L u := log_pos (by change (1:ℝ)<8*u;linarith only [big,lo])
  have xw : 8≤workScale N := by
    have t := mul_le_mul_of_nonneg_left H1 xp.le
    change x*1≤workScale N at t
    linarith only [t,big]
  have ul : 8*u≤log (N:ℝ) := by
    rw [←rootIdentity g.1 g.2.1]
    have t := mul_le_mul_of_nonneg_left xw xp.le
    change x*8≤rootScale N*workScale N at t
    linarith only [t,show u≤x from h.indexUpper]
  have l : TiltedPrimeBand.L u≤lam N := log_le_log (by positivity : (0:ℝ)<8*u) ul
  have l' : log u≤lam N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have ll : log (TiltedPrimeBand.L u)≤lam N := by
    have b := log_le_sub_one_of_pos Lpos
    linarith only [b,l]
  have t := base u u0le (rationalBits N) h.cutoffBits h.saddleLower h.saddleUpper
  change |log (SmoothRatios.Ψ (Cutoff N) (exp (u*log (Cutoff N:ℝ)))/exp (u*log (Cutoff N:ℝ)))+
    u*log u|≤u*(530+log (TiltedPrimeBand.L u)) at t
  rw [←h.exactExponent] at t
  have hu : u*lam N≤H N := mul_le_mul_of_nonneg_right h.indexUpper (zero_le_one.trans g.2.1)
  have logRho : -3*H N≤log (P/(X N:ℝ)) := by
    have a := mul_le_mul_of_nonneg_left l' up.le
    have b := mul_le_mul_of_nonneg_left ll up.le
    have c := mul_le_mul_of_nonneg_left lamBig up.le
    linarith only [(abs_le.mp t).1,a,b,c,hu]
  have num : (X N:ℝ)*exp (-3*H N)≤P := by
    have a := exp_le_exp.mpr logRho
    rw [exp_log (div_pos Pp Xp)] at a
    exact (mul_comm _ _).le.trans ((le_div_iff₀ Xp).mp a)
  have p := (octData q).1
  have hh : (X N:ℝ)=(tops (Height N) (Width N) 1:ℝ) := by simp [X,numeratorEnd,tops]
  have window := (interval u u1le (rationalBits N) (Height N) (Width N) 1 h.cutoffBits h.saddleLower
    h.saddleUpper (hh.symm.trans h.exactExponent)).1
  have Aw : P/8≤A := by
    change SmoothRatios.Ψ (Cutoff N) (X N)/8≤(childNumerators q.val (Cutoff N) (Height N) (Width N)).card
    rw [numeratorSet p h.cutoffGuard,hh]
    exact window
  have Bw : (Width N:ℝ)/(8*log (Width N:ℝ))≤B := by
    change (Width N:ℝ)/(8*log (Width N:ℝ))≤(childDenominatorsAt q.val (Width N)).card
    rw [denominatorSet p h.widthGuard]
    exact denominatorCount rh pm.1 pm.2.1
  exact ⟨(div_le_div_of_nonneg_right num (by norm_num)).trans Aw,Bw⟩

set_option maxHeartbeats 900000 in
theorem referenceFromRH (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Octave N,
    exp (workScale N/1000000)≤m N q.val ∧
    (Width N:ℝ)^2*exp (-5*H N)/(q.val:ℝ)≤m N q.val := by
  filter_upwards [arithmetic,countsFromRH rh,childExponent,geometry,
    scaleTop.eventually_ge_atTop 100000000,timeTop.eventually_ge_atTop 1024,workTop.eventually_ge_atTop 1024] with
    N geom counts ex g xBig Hbig Wbig
  intro q
  have h := geom q
  obtain ⟨al,bl⟩ := counts q
  let A : ℝ := (childNumerators q.val (Cutoff N) (Height N) (Width N)).card
  let B : ℝ := (childDenominatorsAt q.val (Width N)).card
  let V := Width N
  let M := Height N
  let R := m N q.val
  change (X N:ℝ)*exp (-3*H N)/8≤A at al
  change (V:ℝ)/(8*log (V:ℝ))≤B at bl
  have Xp : 0<(X N:ℝ) := by exact_mod_cast (show 0<X N from h.numeratorPositive)
  have Vp : 0<(V:ℝ) := by dsimp only [V];exact_mod_cast (show 0<Width N from (by decide : 0<32).trans_le h.widthLarge)
  have Mp : 0<(M:ℝ) := by dsimp only [M];exact_mod_cast (show 0<Height N from (by decide : 0<32).trans_le h.heightLarge)
  have qpos : 0<(q.val:ℝ) := Nat.cast_pos.mpr (octData q).1.pos
  have Vl : 0<log (V:ℝ) := log_pos (by dsimp only [V];exact_mod_cast (show 1<Width N from (by decide : 1<32).trans_le h.widthLarge))
  have aP : 0<(X N:ℝ)*exp (-3*H N)/8 := div_pos (mul_pos Xp (exp_pos _)) (by norm_num)
  have bP : 0<(V:ℝ)/(8*log (V:ℝ)) := div_pos Vp (mul_pos (by norm_num) Vl)
  have Ap : 0<A := aP.trans_le al
  have Bp : 0<B := bP.trans_le bl
  have Rp : 0<R := div_pos (mul_pos Ap Bp) (mul_pos qpos Mp)
  have a := log_le_log aP al
  rw [log_div (mul_pos Xp (exp_pos _)).ne' (by norm_num),log_mul Xp.ne' (exp_pos _).ne',log_exp] at a
  have b := log_le_log bP bl
  rw [log_div Vp.ne' (mul_pos (by norm_num) Vl).ne',log_mul (by norm_num) Vl.ne'] at b
  have Rlog : log R=log A+log B-log (q.val:ℝ)-log (M:ℝ) := by
    change log (A*B/((q.val:ℝ)*M))=_
    rw [log_div (mul_pos Ap Bp).ne' (mul_pos qpos Mp).ne',log_mul Ap.ne' Bp.ne',log_mul qpos.ne' Mp.ne'];ring
  have ll : log (log (V:ℝ))≤lam N := by
    have t : log (V:ℝ)≤(3/5:ℝ)*log (childY N:ℝ) := ex.2.2.2
    have wp : 0<workScale N := by linarith only [Wbig]
    have r := mul_le_mul_of_nonneg_right xBig wp.le
    rw [rootIdentity g.1 g.2.1] at r
    exact log_le_log Vl (by linarith only [r,t,ex.2.1,wp])
  have lh : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
    (Real.one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3))
  have c8 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)
  have c2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have low : 2*log (V:ℝ)-log (q.val:ℝ)-5*H N≤log R := by
    linarith only [a,b,Rlog,ll,lh,h.integerFloorLoss,Hbig,c8,c2]
  have pay : (100000000:ℝ)*H N≤workScale N := mul_le_mul_of_nonneg_right xBig (by linarith only [Hbig])
  have expFloor : workScale N/1000000≤log R := by linarith only [h.pointSupply,low,pay,Hbig]
  refine ⟨by simpa only [exp_log Rp] using exp_le_exp.mpr expFloor,?_⟩
  have t : 0<(V:ℝ)^2*exp (-5*H N)/(q.val:ℝ) := div_pos (mul_pos (pow_pos Vp 2) (exp_pos _)) qpos
  apply (log_le_log_iff t Rp).mp
  rw [log_div (mul_pos (pow_pos Vp 2) (exp_pos _)).ne' qpos.ne',log_mul (pow_pos Vp 2).ne' (exp_pos _).ne',
    log_exp,log_pow,Nat.cast_ofNat]
  linarith only [low]

set_option maxHeartbeats 800000 in
theorem allowanceBound {C : ℝ} (C0 : 0≤C) {q y M V Q : ℕ} (M32 : 32≤M)
    (Vq : V<q) (hQ : Q∈fieldPrimes M) (B1 : 1≤(childDenominatorsAt q V).card)
    (central : 32*C*(q:ℝ)^(33/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)≤(childNumerators q y M V).card) :
    childAllowance C q M V Q≤childReference q y M V/4 := by
  let A : ℝ := (childNumerators q y M V).card
  let B : ℝ := (childDenominatorsAt q V).card
  let F : ℝ := C*(q:ℝ)^(1/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ)
  let S := sqrt (B*(1+((V+1:ℕ):ℝ)/q))
  have F0 : 0≤F := by dsimp only [F];positivity
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have bp : 0<B := by dsimp only [B];exact_mod_cast (show 0<(childDenominatorsAt q V).card by omega)
  have b1 : 1≤B := by dsimp only [B];exact_mod_cast B1
  have wu : ((V+1:ℕ):ℝ)/(q:ℝ)≤1 := (div_le_one qp).mpr (Nat.cast_le.mpr Vq)
  have cap : S≤2*B := by
    dsimp only [S]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h := mul_le_mul_of_nonneg_left (add_le_add_right wu 1) bp.le
    nlinarith only [h,mul_le_mul_of_nonneg_left b1 bp.le]
  have Qgap : (M:ℝ)/2≤((Q-1:ℕ):ℝ) := by
    have h := (fieldPrimeData hQ).2.1
    have hi : (M:ℝ)≤2*((Q-1:ℕ):ℝ) := by exact_mod_cast (show M≤2*(Q-1) by omega)
    linarith only [hi]
  have Qp : 0<((Q-1:ℕ):ℝ) := (div_pos mp (by norm_num)).trans_le Qgap
  have bar : 32*F*(q:ℝ)≤A := by
    dsimp only [F]
    have qpow : (q:ℝ)^(1/32:ℝ)*(q:ℝ)=(q:ℝ)^(33/32:ℝ) := calc
      _ = (q:ℝ)^(1/32:ℝ)*(q:ℝ)^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [←rpow_add qp];norm_num
    rw [show (32*(C*(q:ℝ)^(1/32:ℝ)*(numeratorEnd M V:ℝ)^(17/32:ℝ))*(q:ℝ))=
      32*C*((q:ℝ)^(1/32:ℝ)*(q:ℝ))*(numeratorEnd M V:ℝ)^(17/32:ℝ) by ring,
      qpow]
    exact central
  have allow : childAllowance C q M V Q=2*F*S/((Q-1:ℕ):ℝ) := by
    unfold childAllowance OriginalSmoothRationalGrid.allowance
    rw [Nat.totient_prime (fieldPrimeData hQ).1]
    dsimp only [F,S,B,SmoothPrefixTransfer.loss]
    norm_num
    ring
  rw [allow]
  have l : 2*F*S≤4*F*B := by nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤2*F by positivity)]
  have u : 2*F*S/((Q-1:ℕ):ℝ)≤(4*F*B)/((M:ℝ)/2) :=
    div_le_div₀ (by positivity) l (div_pos mp (by norm_num)) Qgap
  apply u.trans
  change 4*F*B/((M:ℝ)/2)≤A*B/((q:ℝ)*M)/4
  rw [div_div,div_le_div_iff₀ (div_pos mp (by norm_num)) (mul_pos (mul_pos qp mp) (by norm_num))]
  have h := mul_le_mul_of_nonneg_right bar (show 0≤B*(M:ℝ)/2 by positivity)
  nlinarith only [h]

set_option maxHeartbeats 900000 in
theorem finiteFailureBound (rh : RiemannHypothesis) {q y M V : ℕ} (M32 : 32≤M) (qp : 0<q)
    (mp : 0<childReference q y M V) (priceM : primePrice M≤(M:ℝ)/32)
    (room : productEnd M V≤M^2) :
    failureBound q y M V≤67584*log (M:ℝ)*((productEnd M V).size:ℝ)/childReference q y M V := by
  let A : ℝ := (childNumerators q y M V).card
  let B : ℝ := (childDenominatorsAt q V).card
  let m := childReference q y M V
  let T := productEnd M V
  let Ql := ((3*M/4:ℕ):ℝ)
  let E := envSize M
  let x : ℝ := M
  let l := log x
  have x1 : 1≤x := by change (1:ℝ)≤(M:ℝ);exact_mod_cast (show 1≤M by omega)
  have xp := zero_lt_one.trans_le x1
  have lp : 0<l := log_pos (by change (1:ℝ)<(M:ℝ);exact_mod_cast (show 1<M by omega))
  have qReal : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have Ell : x^2/(64*l)≤E := envLower rh M32 priceM
  have qLo : x/2≤Ql := by
    have a : (M:ℝ)≤2*((3*M/4:ℕ):ℝ) := by exact_mod_cast (show M≤2*(3*M/4) by omega)
    linarith only [a]
  have Qp := (div_pos xp (by norm_num : (0:ℝ)<2)).trans_le qLo
  have Ep := (show (0:ℝ)<x^2/(64*l) by positivity).trans_le Ell
  have env : x^3/(128*l)≤Ql*E := by
    convert mul_le_mul qLo Ell (by positivity : (0:ℝ)≤x^2/(64*l)) Qp.le using 1;ring
  have t1 : (T:ℝ)≤x^2 := by dsimp only [T,x];exact_mod_cast room
  have pad : x^2+4*Real.pi*((T:ℝ)+1)≤33*x^2 := by
    have x2 : 1≤x^2 := one_le_pow₀ (n := 2) x1
    have p := mul_le_mul_of_nonneg_right Real.pi_le_four (show 0≤(T:ℝ)+1 by positivity)
    nlinarith only [t1,x2,p]
  have ref : A*B=m*((q:ℝ)*x) := by
    change A*B=(A*B/((q:ℝ)*x))*((q:ℝ)*x)
    rw [div_mul_cancel₀ _ (mul_pos qReal xp).ne']
  change (x^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*A*B)/(Ql*E*(q:ℝ)*(m/4)^2)≤67584*l*(T.size:ℝ)/m
  rw [mul_assoc (T.size:ℝ),ref]
  have numerator :
      (x^2+4*Real.pi*((T:ℝ)+1))*((T.size:ℝ)*(m*((q:ℝ)*x)))≤33*x^3*(T.size:ℝ)*m*q :=
    (mul_le_mul_of_nonneg_right pad (by positivity)).trans_eq (by ring)
  apply (div_le_div_of_nonneg_right numerator (by positivity)).trans
  rw [div_le_div_iff₀ (by positivity) mp]
  have f := mul_le_mul_of_nonneg_left env (show 0≤67584*l*(T.size:ℝ)*(q:ℝ)*(m/4)^2 by positivity)
  convert f using 1 <;> field_simp [lp.ne'] <;> ring

set_option maxHeartbeats 900000 in
theorem actualAllowance (rh : RiemannHypothesis) {C : ℝ} (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀q : Octave N, ∀Q∈fieldPrimes (Height N),
      childAllowance C q.val (Height N) (Width N) Q≤m N q.val/4 := by
  let K := max C 1
  have Kp : 0<K := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [arithmetic,countsFromRH rh,scaleTop.eventually_ge_atTop 1000,
    workTop.eventually_ge_atTop (100*log (256*K)),timeTop.eventually_ge_atTop 1] with N geom counts xBig wBig H1
  intro q Q hQ
  have d := geom q
  obtain ⟨a,b⟩ := counts q
  let P := (q.val:ℝ)
  let E := (X N:ℝ)
  let B : ℕ := (childDenominatorsAt q.val (Width N)).card
  have qp : 0<P := Nat.cast_pos.mpr (octData q).1.pos
  have Xp : 0<E := by dsimp only [E];exact_mod_cast (show 0<X N from d.numeratorPositive)
  have Vp : 0<(Width N:ℝ) := by exact_mod_cast (show 0<Width N from (by decide : 0<32).trans_le d.widthLarge)
  have Vl : 0<log (Width N:ℝ) := log_pos (by exact_mod_cast (show 1<Width N from (by decide : 1<32).trans_le d.widthLarge))
  have Bp : 0<(B:ℝ) := (div_pos Vp (mul_pos (by norm_num : (0:ℝ)<8) Vl)).trans_le b
  have B1 : 1≤B := Nat.cast_pos.mp Bp
  have wH : 1000*H N≤workScale N := mul_le_mul_of_nonneg_right xBig (by linarith only [H1])
  have Wp : 0<workScale N := by linarith only [wH,H1]
  have l : log (256*K)+(33/32:ℝ)*log P+(17/32:ℝ)*log E+3*H N≤log E := by
    linarith only [d.rootUpper,d.numeratorLower,wH,wBig,Wp]
  have power : 256*K*P^(33/32:ℝ)*E^(17/32:ℝ)*exp (3*H N)≤E := by
    have j := exp_le_exp.mpr l
    rw [exp_add,exp_add,exp_add,exp_log (mul_pos (by norm_num) Kp),exp_log Xp] at j
    rw [Real.rpow_def_of_pos qp,Real.rpow_def_of_pos Xp]
    simpa only [mul_comm (log P),mul_comm (log E)] using j
  have cost : 32*C*P^(33/32:ℝ)*E^(17/32:ℝ)≤E*exp (-3*H N)/8 := by
    have aux := (le_div_iff₀ (exp_pos (3*H N))).mpr power
    have s := mul_le_mul_of_nonneg_right aux (by norm_num : (0:ℝ)≤(1/8:ℝ))
    have ident : (E/exp (3*H N))*(1/8:ℝ)=E*exp (-3*H N)/8 := by
      rw [show -3*H N=-(3*H N) by ring,exp_neg];ring
    rw [ident] at s
    have t : 32*C*P^(33/32:ℝ)*E^(17/32:ℝ)≤32*K*P^(33/32:ℝ)*E^(17/32:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (rpow_nonneg qp.le _)) (rpow_nonneg Xp.le _)
    exact t.trans ((show 32*K*P^(33/32:ℝ)*E^(17/32:ℝ)=(256*K*P^(33/32:ℝ)*E^(17/32:ℝ))*(1/8:ℝ) by ring).le.trans s)
  exact allowanceBound C0 d.heightLarge d.widthGuard hQ B1 (cost.trans a)

set_option maxHeartbeats 900000 in
theorem explicitFailure (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀q : Octave N,
    Price N q.val≤exp (-workScale N/2000000) := by
  filter_upwards [arithmetic,referenceFromRH rh,primeMargins,mainRanges,geometry,
    scaleTop.eventually_ge_atTop 100000000,lamTop.eventually_ge_atTop 67590,workTop.eventually_ge_atTop 1024] with
    N geom ref pm regs g aBig lBig wBig
  intro q
  have box := geom q
  let M := Height N
  let V := Width N
  let T := productEnd M V
  let W := workScale N
  let F := 67584*log (M:ℝ)*(T.size:ℝ)
  have mp : 0<m N q.val := (exp_pos _).trans_le (ref q).1
  have Tp : 0<T := Nat.mul_pos box.numeratorPositive ((by decide : 0<32).trans_le box.widthLarge)
  have Ml : 0<log (M:ℝ) := by
    change 0<log (Height N:ℝ)
    linarith only [regs.2.2.2.2.1,wBig]
  have Wp : 0<W := by linarith only [wBig]
  have MHi : log (M:ℝ)≤(5/4:ℝ)*W := regs.2.2.2.2.2.1
  have limit : 100000000*W≤log (N:ℝ) := by
    have h := mul_le_mul_of_nonneg_right aBig Wp.le
    change _≤rootScale N*workScale N at h
    rwa [rootIdentity g.1 g.2.1] at h
  have Mlog : log (log (M:ℝ))≤lam N := log_le_log Ml (by linarith only [limit,MHi,Wp])
  have Tsize : (T.size:ℝ)≤6*W := by
    have h := log_le_log (Nat.cast_pos.mpr Tp) (show (T:ℝ)≤(M:ℝ)^2 by dsimp only [T,M,V];exact_mod_cast box.productGuard)
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [h,logSize Tp,MHi,wBig]
  have Tl : log (T.size:ℝ)≤5+lam N := by
    have s := log_le_log (show 0<(T.size:ℝ) from Nat.cast_pos.mpr (Nat.size_pos.mpr Tp))
      (show (T.size:ℝ)≤6*log (N:ℝ) by linarith only [Tsize,limit,Wp])
    have np : 0<log (N:ℝ) := by linarith only [limit,Wp]
    rw [log_mul (by norm_num) np.ne'] at s
    change log (T.size:ℝ)≤log 6+lam N at s
    linarith only [s,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
  have Fp : 0<F := mul_pos (mul_pos (by norm_num) Ml) (Nat.cast_pos.mpr (Nat.size_pos.mpr Tp))
  have f : F≤exp (W/10000000) := by
    apply (log_le_log_iff Fp (exp_pos _)).mp
    dsimp only [F]
    rw [log_mul (mul_pos (by norm_num) Ml).ne' (Nat.cast_pos.mpr (Nat.size_pos.mpr Tp)).ne',
      log_mul (by norm_num) Ml.ne',log_exp]
    have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<67584)
    have lh : lam N≤H N := le_mul_of_one_le_left (zero_le_one.trans g.2.1)
      (Real.one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3))
    have h := mul_le_mul_of_nonneg_right aBig (zero_le_one.trans (g.2.1.trans lh))
    change (100000000:ℝ)*H N≤W at h
    linarith only [a,lBig,Mlog,Tl,lh,h]
  have before := finiteFailureBound rh box.heightLarge (octData q).1.pos mp pm.2.2 box.productGuard
  change Price N q.val≤F/m N q.val at before
  refine before.trans ((div_le_div₀ (exp_pos _).le f (exp_pos _) (ref q).1).trans ?_)
  rw [←exp_sub,exp_le_exp]
  linarith only [Wp]

def quota (N : ℕ) : ℕ := ⌊exp (workScale N/1000000)/2⌋₊

set_option maxHeartbeats 800000 in
theorem childOriginalLaw (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) :
    ∃C : ℝ, 0≤C ∧ ∀ᶠ N : ℕ in atTop,∀q : Octave N,
      0<envSize (Height N) ∧ 0<m N q.val ∧
      (∀Q∈fieldPrimes (Height N),childAllowance C q.val (Height N) (Width N) Q≤m N q.val/4) ∧
      Price N q.val≤exp (-workScale N/2000000) ∧
      (by letI : Fact q.val.Prime := ⟨(octData q).1⟩
          exact badProbability q.val (Cutoff N) (Height N) (Width N)≤exp (-workScale N/2000000)) ∧
      (∀Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
        admissible q.val Q r s → ¬IsDeficient N q.val Q r s →
        m N q.val/2≤(childCount q.val (Cutoff N) (Height N) (Width N) Q r s:ℝ) ∧
        quota N≤(childBox q.val (Cutoff N) (Height N) (Width N) Q r s).card) := by
  obtain ⟨C,C0,defic⟩ := deficientProbability grh
  refine ⟨C,C0,?_⟩
  filter_upwards [arithmetic,referenceFromRH rh,primeMargins,actualAllowance rh C0,explicitFailure rh] with
    N geom ref pm allowances err
  intro q
  letI : Fact q.val.Prime := ⟨(octData q).1⟩
  let d := geom q
  have mp : 0<m N q.val := (exp_pos _).trans_le (ref q).1
  have Mp : 0<Height N := (by decide : 0<32).trans_le d.heightLarge
  have lMp : 0<log (Height N:ℝ) := log_pos (by exact_mod_cast (show 1<Height N from (by decide : 1<32).trans_le d.heightLarge))
  have env := (show (0:ℝ)<(Height N:ℝ)^2/(64*log (Height N:ℝ)) by positivity).trans_le (envLower rh d.heightLarge pm.2.2)
  have prob := defic q.val (Cutoff N) (Height N) (Width N) Mp (d.cutoffGuard.le.trans d.modulusGuard)
    (d.widthGuard.le.trans d.modulusGuard) d.modulusGuard env mp (allowances q)
  refine ⟨env,mp,allowances q,err q,prob.trans (err q),?_⟩
  intro Q hQ r hr s slope good
  have atLeast : m N q.val/2≤(childCount q.val (Cutoff N) (Height N) (Width N) Q r s:ℝ) :=
    le_of_not_gt (fun b => good ⟨slope,b⟩)
  refine ⟨atLeast,?_⟩
  rw [←childBoxCount hQ hr s slope]
  have k : (quota N:ℝ)≤(childCount q.val (Cutoff N) (Height N) (Width N) Q r s:ℝ) :=
    (Nat.floor_le (show 0≤exp (workScale N/1000000)/2 by positivity)).trans
      ((div_le_div_of_nonneg_right (ref q).1 (by norm_num : (0:ℝ)≤2)).trans atLeast)
  exact Nat.cast_le.mp k

def rawBox (q M V Q r : ℕ) (s : ZMod q) : Finset (ℕ×ℕ) :=
  ((range V) ×ˢ Ioc (V/2) (3*V/4)).filter (fun z =>
    let v := r*z.2-Q*z.1
    Q*z.1<r*z.2 ∧ M*V≤16*v ∧ 8*v≤M*V ∧ (z.1:ZMod q)=s*(z.2:ZMod q) ∧ ¬q∣z.2)

theorem childSubsetRaw {q y M V Q r : ℕ} (qV : V<q) (s : ZMod q) :
    childBox q y M V Q r s⊆rawBox q M V Q r s := by
  intro z hz
  obtain ⟨h,a,b,c,_,_,sl⟩ := mem_filter.mp hz
  obtain ⟨za,zb⟩ := mem_product.mp h
  have db := denominatorData zb
  have nb : ¬q∣z.2 := fun d => (not_le_of_gt ((denominatorLe zb).trans_lt qV)) (Nat.le_of_dvd db.1.pos d)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨za,(mem_filter.mp zb).1⟩,a,b,c,sl,nb⟩

set_option maxHeartbeats 900000 in
theorem determinantCard {q V : ℕ} (qp : 0<q) (s : ZMod q) (S : Finset (ℕ×ℕ))
    (box : ∀w∈S,w.1≤V ∧ V/2<w.2 ∧ w.2≤V ∧ (w.1:ZMod q)=s*(w.2:ZMod q))
    {v : ℕ×ℕ} (hv : v∈S) (primitive : v.1.Coprime v.2) : S.card≤2*(V^2/q)+1 := by
  let A := V^2/q
  let g := fun w : ℕ×ℕ => sourceDet v w/(q:ℤ)
  have vv := box v hv
  have label (w : ℕ×ℕ) (hw : w∈S) : (q:ℤ)∣sourceDet v w := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold sourceDet
    push_cast
    rw [vv.2.2.2,(box w hw).2.2.2]
    ring
  have gval (w : ℕ×ℕ) (hw : w∈S) : g w*(q:ℤ)=sourceDet v w := Int.ediv_mul_cancel (label w hw)
  have detBound (w : ℕ×ℕ) (hw : w∈S) : (sourceDet v w).natAbs≤V^2 := by
    have sp := box w hw
    have a := Nat.mul_le_mul vv.1 sp.2.2.1
    have b := Nat.mul_le_mul sp.1 vv.2.2.1
    have a' : (v.1:ℤ)*w.2≤(V:ℤ)^2 := by rw [sq];exact_mod_cast a
    have b' : (w.1:ℤ)*v.2≤(V:ℤ)^2 := by rw [sq];exact_mod_cast b
    have t : |sourceDet v w|≤(V:ℤ)^2 := by
      rw [abs_le]
      unfold sourceDet
      exact ⟨by linarith only [b',show 0≤(v.1:ℤ)*w.2 by positivity],
        by linarith only [a',show 0≤(w.1:ℤ)*v.2 by positivity]⟩
    rw [Int.abs_eq_natAbs] at t
    exact_mod_cast t
  have img (w : ℕ×ℕ) (hw : w∈S) : g w∈Icc (-(A:ℤ)) (A:ℤ) := by
    have t := congrArg Int.natAbs (gval w hw)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at t
    have c : (g w).natAbs≤A := (Nat.le_div_iff_mul_le qp).mpr (t.le.trans (detBound w hw))
    have ab : |g w|≤(A:ℤ) := by rw [Int.abs_eq_natAbs];exact_mod_cast c
    exact mem_Icc.mpr (abs_le.mp ab)
  have unique : Set.InjOn g (S:Set (ℕ×ℕ)) := by
    intro w hw t ht eq
    have wbox := box w hw
    have tbox := box t ht
    have e : sourceDet v w=sourceDet v t := by rw [←gval w hw,←gval t ht,eq]
    unfold sourceDet at e
    have cop : IsCoprime (v.2:ℤ) (v.1:ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr primitive.symm
    have dvd : (v.2:ℤ)∣(w.2:ℤ)-(t.2:ℤ) := cop.dvd_of_dvd_mul_left ⟨(w.1:ℤ)-(t.1:ℤ),by linear_combination e⟩
    have delta : |(w.2:ℤ)-(t.2:ℤ)|<(v.2:ℤ) := by
      rw [abs_lt]
      obtain ⟨_,v2,_,_⟩ := vv
      obtain ⟨_,w2,wh,_⟩ := wbox
      obtain ⟨_,t2,th,_⟩ := tbox
      constructor <;> omega
    have b : w.2=t.2 := by
      by_contra! h
      have nz : 0<((w.2:ℤ)-(t.2:ℤ)).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast h))
      have dv := Int.natAbs_dvd_natAbs.mpr dvd
      rw [Int.natAbs_natCast] at dv
      rw [Int.abs_eq_natAbs] at delta
      have f := Nat.le_of_dvd nz dv
      exact (not_lt_of_ge (show (v.2:ℤ)≤(((w.2:ℤ)-(t.2:ℤ)).natAbs:ℤ) by exact_mod_cast f)) delta
    have dz : (v.2:ℤ)≠0 := by obtain ⟨_,h,_,_⟩ := vv;omega
    have aEq : (w.1:ℤ)*(v.2:ℤ)=(t.1:ℤ)*(v.2:ℤ) := by rw [b] at e;linarith only [e]
    exact Prod.ext (by exact_mod_cast mul_right_cancel₀ dz aEq) b
  have n := card_le_card_of_injOn g img unique
  rw [Int.card_Icc] at n
  have h : ((A:ℤ)+1- -(A:ℤ))=((2*A+1:ℕ):ℤ) := by push_cast;ring
  rw [h,Int.toNat_natCast] at n
  exact n

theorem rawCard {q M V Q r y : ℕ} (qp : 0<q) (qV : V<q) (s : ZMod q)
    (supply : (childBox q y M V Q r s).Nonempty) : (rawBox q M V Q r s).card≤2*(V^2/q)+1 := by
  obtain ⟨v,hv⟩ := supply
  have p : v.1.Coprime v.2 := (mem_filter.mp hv).2.2.2.2.2.1
  refine determinantCard qp s _ ?_ (childSubsetRaw qV s hv) p
  intro w hw
  obtain ⟨h,_,_,_,slope,_⟩ := mem_filter.mp hw
  obtain ⟨a,b⟩ := mem_product.mp h
  exact ⟨(mem_range.mp a).le,(mem_Ioc.mp b).1,(mem_Ioc.mp b).2.trans (by omega),slope⟩

def rankSpace (T : ℕ) : ℕ := 2^(T-1).size

theorem rankSpaceBounds {T : ℕ} (Tp : 0<T) : T≤rankSpace T ∧ rankSpace T≤2*T := by
  have low := Nat.lt_size_self (T-1)
  refine ⟨by simpa only [rankSpace,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤T by omega)] using Nat.succ_le_iff.mpr low,?_⟩
  by_cases h : (T-1).size=0
  · simp only [rankSpace,h,pow_zero];omega
  · let k := (T-1).size-1
    have ks : k+1=(T-1).size := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
    have t := Nat.lt_size.mp (show k<(T-1).size by omega)
    unfold rankSpace
    rw [←ks,pow_succ]
    omega

def rankRationalMass (N q Q r : ℕ) (s : ZMod q) : ℝ :=
  (childBox q (Cutoff N) (Height N) (Width N) Q r s).card/
    (rankSpace (rawBox q (Height N) (Width N) Q r s).card:ℝ)

set_option maxHeartbeats 900000 in
theorem actualRankMass (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) : ∀ᶠ N : ℕ in atTop,
    ∀q : Octave N,∀Q∈fieldPrimes (Height N),∀r∈offsets (Height N),∀s : ZMod q.val,
      admissible q.val Q r s → ¬IsDeficient N q.val Q r s →
      exp (-6*H N)≤rankRationalMass N q.val Q r s := by
  obtain ⟨C,_,law⟩ := childOriginalLaw rh grh
  filter_upwards [law,arithmetic,referenceFromRH rh,timeTop.eventually_ge_atTop 12,
    workTop.eventually_ge_atTop 1024] with N counts geom ref Hlarge Wbig
  intro q Q hQ r hr s slope good
  letI : Fact q.val.Prime := ⟨(octData q).1⟩
  let T := (rawBox q.val (Height N) (Width N) Q r s).card
  let B := childBox q.val (Cutoff N) (Height N) (Width N) Q r s
  let v : ℝ := Width N
  let p : ℝ := q.val
  have d := geom q
  have count : m N q.val/2≤(B.card:ℝ) := by
    have h := ((counts q).2.2.2.2.2 Q hQ r hr s slope good).1
    rwa [childBoxCount hQ hr s slope] at h
  have mp : 0<m N q.val := (counts q).2.1
  have bpos : 0<(B.card:ℝ) := (div_pos mp (by norm_num)).trans_le count
  have ne : B.Nonempty := card_pos.mp (Nat.cast_pos.mp bpos)
  have Tpos : 0<T := (Nat.cast_pos.mp bpos).trans_le (card_le_card (childSubsetRaw d.widthGuard s))
  have qp : 0<p := Nat.cast_pos.mpr (octData q).1.pos
  have vp : 0<v := by dsimp only [v];exact_mod_cast (show 0<Width N from (by decide : 0<32).trans_le d.widthLarge)
  have point : (1:ℝ)≤v^2/p := by
    have vol : log p≤log (v^2) := by
      rw [log_pow,Nat.cast_ofNat]
      linarith only [d.pointSupply,Wbig]
    exact (one_le_div qp).mpr ((log_le_log_iff qp (pow_pos vp 2)).mp vol)
  have cr := rawCard (octData q).1.pos d.widthGuard s ne
  have Tsize : (T:ℝ)≤3*(v^2/p) := by
    have z : (T:ℝ)≤2*((((Width N)^2/q.val):ℕ):ℝ)+1 := by dsimp only [T];exact_mod_cast cr
    have f : (((Width N)^2/q.val:ℕ):ℝ)≤v^2/p := (le_div_iff₀ qp).mpr (by
      dsimp only [v,p];exact_mod_cast Nat.div_mul_le_self ((Width N)^2) q.val)
    linarith only [z,f,point]
  have rank := (rankSpaceBounds Tpos).2
  have rankp : 0<(rankSpace T:ℝ) := by unfold rankSpace;positivity
  have ranked : (rankSpace T:ℝ)≤6*(v^2/p) := by
    have z : (rankSpace T:ℝ)≤2*(T:ℝ) := by exact_mod_cast rank
    linarith only [z,Tsize]
  have quarter : v^2*exp (-5*H N)/p/2≤(B.card:ℝ) :=
    (div_le_div_of_nonneg_right (ref q).2 (by norm_num : (0:ℝ)≤2)).trans count
  have rat : exp (-5*H N)/12≤rankRationalMass N q.val Q r s := by
    change exp (-5*H N)/12≤(B.card:ℝ)/(rankSpace T:ℝ)
    apply (le_div_iff₀ rankp).mpr
    have a := mul_le_mul_of_nonneg_left ranked (show 0≤exp (-5*H N)/12 by positivity)
    exact a.trans ((show exp (-5*H N)/12*(6*(v^2/p))=v^2*exp (-5*H N)/p/2 by ring).le.trans quarter)
  apply le_trans _ rat
  have lg12 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<12)
  rw [←exp_log (by norm_num : (0:ℝ)<12),←exp_sub,exp_le_exp]
  linarith only [Hlarge,lg12]

end FifthChildRationalPopulation
#print axioms FifthChildRationalPopulation.childOriginalLaw
#print axioms FifthChildRationalPopulation.actualRankMass
