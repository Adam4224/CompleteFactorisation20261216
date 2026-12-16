module

public import ComparableBoxIndices
public import ShortDescent
public import MainInternalRational

@[expose] public section

/-! Astra 6.2. One set of the original signed-score constants for all
boxes with the printed main and auxiliary orders of magnitude. The
actual cutoffs are integer powers of two and the original score sizes
are used even when the smooth cutoff has logarithm of order H. -/
noncomputable section
namespace OriginalUniformSignedScales

open Filter Real IntegerInputScales
open scoped Topology

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def levelY (e : ℕ) := log (((2^e:ℕ):ℝ))
def tilt (e : ℕ) (u : ℝ) := 64*TiltedPrimeBand.L u/levelY e
def maxTilt (C : ℝ) := 128*C^2
def power (C : ℝ) := 128*C

structure Prices (N e : ℕ) (u C ρ J : ℝ) : Prop where
  comparable : ComparableBoxIndices.Ranges N u (maxTilt C) ρ J
  inside : IntegerPhaseDenominator.z N≤2^e
  logCutoff : 16*H N≤levelY e*L N
  tiltBound : tilt e u≤maxTilt C/u
  scoreTilt : tilt e u≤ScaleUnitSieve.tau (IntegerPhaseDenominator.z N)
  shift : ∀G : ℝ,log G≤C*levelY e → log G≤levelY e*(TiltedPrimeBand.L u)^5/2
  cap : ∀G : ℝ,0<G → log G≤C*levelY e → G^(tilt e u)≤u^(power C)
  room : log ((IntegerPhaseDenominator.U N ρ*
    max (IntegerPhaseDenominator.z N^IntegerPhaseDenominator.ν N) (2^e):ℕ):ℝ)≤
      levelY e*(TiltedPrimeBand.L u)^5/2
  width : ∀w : ℝ,(D N)^(1/3:ℝ)*levelY e≤C*w →
    levelY e*(L N)^24+H N*(L N)^8≤w
  discrepancy : ρ*H N+IntegerPhaseDenominator.r N ρ≤ShortDescent.work N/C

/-- The constants are independent of the level. In particular the
proof of score room places no upper bound of order Y on log U. -/
theorem across (C ρ : ℝ) (C1 : 1≤C) (ρ0 : 0≤ρ) :
    ∃J : ℝ,0≤J ∧ ∀ᶠ N : ℕ in atTop,∀(e : ℕ) (u : ℝ),
    (D N)^(1/3:ℝ)≤C*u → u≤C*(D N)^(1/3:ℝ) →
    H N≤C*levelY e → Prices N e u C ρ J := by
  have C0 := zero_le_one.trans C1
  have Cp := zero_lt_one.trans_le C1
  have A0 : 0≤maxTilt C := by dsimp only [maxTilt]; positivity
  obtain ⟨J,J0,ranges⟩ := ComparableBoxIndices.uniform C (maxTilt C) ρ C1 A0 ρ0
  refine ⟨J,J0,?_⟩
  have scaleTop := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have money := ShortDescent.logarithmBudget (C*(C+1)) (by positivity) 24
    (by norm_num : (0:ℝ)<1/3)
  filter_upwards [ranges,IntegerInputScales.schedule ρ,geometry,money,
    lamTop.eventually_ge_atTop (4*J*C^2),Ltop.eventually_ge_atTop (512*C),
    scaleTop.eventually_ge_atTop (C*(3*ρ+1))]
    with N common sc g width lamLarge lLarge debt
  intro e u ul uh yh
  let Y := levelY e
  let a := (D N)^(1/3:ℝ)
  let l := L N
  let Lu := TiltedPrimeBand.L u
  let z := IntegerPhaseDenominator.z N
  let U := IntegerPhaseDenominator.U N ρ
  let ν := IntegerPhaseDenominator.ν N
  let y : ℕ := 2^e
  let γ := tilt e u
  have r := common u ul uh
  have a1 : 1≤a := one_le_rpow g.1 (by norm_num)
  have a0 := zero_le_one.trans a1
  have l1 : 1≤l := by linarith only [sc.2.1]
  have l0 := zero_le_one.trans l1
  have lp := zero_lt_one.trans_le g.2.1
  have hEq : a*lam N=H N := rfl
  have hp : 0<H N := hEq ▸ mul_pos (zero_lt_one.trans_le a1) lp
  have Yp : 0<Y := pos_of_mul_pos_right (hp.trans_le yh) C0
  have up : 0<u := by linarith only [r.u8]
  have u8 := r.u8
  have lu := r.logUpper
  change Lu≤l at lu
  have lLu := r.logLower
  change l≤5*Lu at lLu
  have Lu1 : 1≤Lu := by linarith only [lLu,sc.2.1]
  have Lu0 := zero_le_one.trans Lu1
  have ylog : log (y:ℝ)=Y := rfl
  have yf : 0<(y:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have H16 := sc.2.2.2.2.2.2.1
  change l^16≤H N at H16
  change 512*C≤l at lLarge
  have pay (j : ℕ) (j15 : j≤15) : 512*l^j≤Y := by
    have lift := mul_le_mul_of_nonneg_right lLarge (pow_nonneg l0 15)
    have base := pow_le_pow_right₀ l1 j15
    have pay := mul_le_mul_of_nonneg_left base (by positivity : 0≤512*C)
    apply le_of_mul_le_mul_left _ Cp
    nlinarith only [lift,H16,yh,pay]
  have Lpow : (256:ℝ)*C≤Lu^5 := by
    have four := lLarge.trans lLu
    have p := pow_le_pow_right₀ Lu1 (show 1≤5 by decide)
    rw [pow_one] at p
    have pow := pow_le_pow_right₀ Lu1 (show 2≤5 by decide)
    have low : 16≤Lu := by linarith only [four,C1]
    have sq := mul_le_mul_of_nonneg_right low Lu0
    nlinarith only [p,pow,sq,four]
  have zCost := r.large
  change log (2*(z:ℝ))≤Lu^5 at zCost
  have logLift := pow_le_pow_left₀ Lu0 lu 5
  have az : 0≤IntegerPhaseDenominator.a N := by
    unfold IntegerPhaseDenominator.a
    exact mul_nonneg (by unfold B; positivity) (log_nonneg g.1)
  have zp := (RoundedScoreCutoffs.ceilLog az).1
  have zr : 0<(z:ℝ) := Nat.cast_pos.mpr zp
  have z1 : (1:ℝ)≤(z:ℝ) := Nat.one_le_cast.mpr zp
  have zlog : log (z:ℝ)≤l^5 := by
    have q := zCost.trans logLift
    rw [log_mul (by norm_num) zr.ne'] at q
    linarith only [q,log_nonneg (by norm_num : (1:ℝ)≤2)]
  have inside : z≤y := Nat.cast_le.mp ((log_le_log_iff zr yf).mp (by
    rw [ylog]; nlinarith only [zlog,pay 5 (by decide),pow_nonneg l0 5]))
  have cut : 16*H N≤Y*l := by
    have i := mul_le_mul_of_nonneg_right lLarge Yp.le
    nlinarith only [i,yh,hp.le]
  have γz : 0≤γ := div_nonneg (mul_nonneg (by norm_num) Lu0) Yp.le
  have Ygamma : γ*Y=64*Lu := div_mul_cancel₀ _ Yp.ne'
  have gA : γ≤maxTilt C/u := by
    change (64*Lu/Y)≤(128*C^2)/u
    rw [div_le_div_iff₀ Yp up]
    have up' := mul_le_mul lu uh up.le l0
    change Lu*u≤l*(C*a) at up'
    have twice := mul_le_mul_of_nonneg_left g.2.2.2.1 (mul_nonneg C0 a0)
    have h := mul_le_mul_of_nonneg_left yh C0
    rw [←hEq] at h
    nlinarith only [up',twice,h]
  have score : γ≤ScaleUnitSieve.tau z := by
    have zL : 0<log (2*(z:ℝ)) := log_pos (by linarith only [z1])
    change 64*Lu/Y≤1/log (2*(z:ℝ))
    rw [div_le_div_iff₀ Yp zL]
    have b := mul_le_mul lu (zCost.trans logLift) zL.le l0
    nlinarith only [b,pay 6 (by decide),pow_nonneg l0 6]
  have UC : log (U:ℝ)≤Y*Lu^5/4 := by
    have hlog : 0≤RoundedScoreCutoffs.highLog ρ (H N) (IntegerPhaseDenominator.a N) z :=
      mul_nonneg (mul_nonneg (by linarith only [ρ0]) (by positivity))
        (log_nonneg (by linarith only [z1]))
    have limit := (RoundedScoreCutoffs.ceilLog hlog).2.2
    change log (U:ℝ)≤_ at limit
    have price := r.largeRange
    change RoundedScoreCutoffs.highLog ρ (H N) (IntegerPhaseDenominator.a N) z+log 2≤J*u*Lu^5 at price
    have payu : 4*J*u≤Y := by
      apply le_of_mul_le_mul_left _ Cp
      have b := mul_le_mul_of_nonneg_left uh (mul_nonneg (by norm_num : (0:ℝ)≤4) J0)
      change 4*J*u≤4*J*(C*a) at b
      have c := mul_le_mul_of_nonneg_right b C0
      have aPay := mul_le_mul_of_nonneg_right lamLarge a0
      nlinarith only [c,aPay,yh,hEq]
    have out := mul_le_mul_of_nonneg_right payu (pow_nonneg Lu0 5)
    linarith only [limit,price,out]
  have Ur : 0<(U:ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have zν : log ((z^ν:ℕ):ℝ)≤Y*Lu^5/4 := by
    have vb : (ν:ℝ)≤2*l^2 := by
      have c := Nat.ceil_lt_add_one (sq_nonneg l)
      change (ν:ℝ)<l^2+1 at c
      linarith only [c,one_le_pow₀ (n := 2) l1]
    have cut := zCost
    rw [log_mul (by norm_num) zr.ne'] at cut
    have zh : log (z:ℝ)≤Lu^5 := by linarith only [cut,log_nonneg (by norm_num : (1:ℝ)≤2)]
    have a := mul_le_mul vb zh (log_natCast_nonneg z) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg l))
    have b := mul_le_mul_of_nonneg_right (pay 2 (by decide)) (pow_nonneg Lu0 5)
    rw [Nat.cast_pow,log_pow]
    nlinarith only [a,b,pow_nonneg l0 2,pow_nonneg Lu0 5]
  have maxBound : log ((max (z^ν) y:ℕ):ℝ)≤Y*Lu^5/4 := by
    rcases le_total (z^ν) y with h|h
    · rw [max_eq_right h,ylog]
      have a := mul_le_mul_of_nonneg_left Lpow Yp.le
      nlinarith only [a,mul_le_mul_of_nonneg_right C1 Yp.le,Yp.le]
    · rw [max_eq_left h]; exact zν
  have tot : log ((U*max (z^ν) y:ℕ):ℝ)≤Y*Lu^5/2 := by
    have mp : 0<((max (z^ν) y:ℕ):ℝ) := yf.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    rw [Nat.cast_mul,log_mul Ur.ne' mp.ne']
    linarith only [UC,maxBound]
  have terminal : ρ*H N+IntegerPhaseDenominator.r N ρ≤ShortDescent.work N/C := by
    have al := sc.2.2.2.2.2.2.2.1
    have b := pow_le_pow_right₀ l1 (show 5≤16 by decide)
    change 8*B N*log (D N)≤l^5/4 at al
    have p : 13*B N*log (D N)≤H N := by linarith only [al,b,H16,pow_nonneg l0 5]
    have debt' : C*(3*ρ+1)≤a := debt
    apply (le_div_iff₀ Cp).mpr
    have dd := mul_le_mul_of_nonneg_right debt' hp.le
    have ee := mul_le_mul_of_nonneg_right p C0
    change _≤a*H N
    unfold IntegerPhaseDenominator.r
    nlinarith only [dd,ee]
  refine ⟨r,inside,cut,gA,score,?_,?_,tot,?_,terminal⟩
  · intro G h
    have c := mul_le_mul_of_nonneg_left Lpow Yp.le
    nlinarith only [h,c,mul_nonneg C0 Yp.le]
  · intro G Gp Glog
    have top := mul_le_mul_of_nonneg_right Glog γz
    have logu : Lu≤2*log u := by
      change log (8*u)≤_
      rw [log_mul (by norm_num) up.ne']
      linarith only [log_le_log (by norm_num : (0:ℝ)<8) u8]
    have paid := mul_le_mul_of_nonneg_left logu (by positivity : 0≤64*C)
    change G^γ≤u^(128*C)
    rw [rpow_def_of_pos Gp,rpow_def_of_pos up,exp_le_exp]
    calc
      _≤(C*Y)*γ := top
      _=C*(γ*Y) := by ring
      _≤_ := by rw [Ygamma];nlinarith only [paid]
  · intro w yes
    apply le_of_mul_le_mul_left _ Cp
    have p := mul_le_mul_of_nonneg_right width Yp.le
    have b := mul_le_mul yh (pow_le_pow_right₀ l1 (show 8≤24 by decide))
      (pow_nonneg l0 8) (mul_nonneg C0 Yp.le)
    change H N*l^8≤C*Y*l^24 at b
    have pp := mul_le_mul_of_nonneg_left b C0
    change C*(C+1)*l^24*Y≤a*Y at p
    nlinarith only [p,pp,yes]

/-- The divided scalar saddle at either end of the main range or in
an auxiliary range. The logarithmic alphabet can be of order H. -/
theorem saddleScale (C T : ℝ) (C1 : 1≤C) :
    ∀ᶠ N : ℕ in atTop,∀(e : ℕ) (u : ℝ),
    (D N)^(1/3:ℝ)≤C*u → u≤C*(D N)^(1/3:ℝ) →
    H N≤C*levelY e → levelY e≤C*ShortDescent.work N →
    let Y := levelY e
    let β := SmoothRatios.saddle e (u*Y)
    64≤e ∧ T≤u ∧ u≤Y ∧ Y≤u^4 ∧ 3/4≤β ∧ β≤1 ∧ (1-β)*Y≤32*TiltedPrimeBand.L u := by
  obtain ⟨u₀,shape⟩ := eventually_atTop.mp TiltedPhysicalBand.parameters
  let old := max T u₀
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have C0 := zero_le_one.trans C1
  have Cp := zero_lt_one.trans_le C1
  filter_upwards [geometry,ShortDescent.logarithmBudget 2 (by norm_num) 1 (by norm_num : (0:ℝ)<1/3),
    grow.eventually_ge_atTop (max (C*old) (max (64*C) (C^5))),lamTop.eventually_ge_atTop (C^2)]
    with N g short aBig lamBig
  intro e u uL uU YL YU Y β
  let a := (D N)^(1/3:ℝ)
  have a1 : 1≤a := one_le_rpow g.1 (by norm_num)
  have a0 := zero_le_one.trans a1
  have up := pos_of_mul_pos_right ((zero_lt_one.trans_le a1).trans_le uL) C0
  have H : H N=a*lam N := rfl
  have W : ShortDescent.work N=a^2*lam N := by change a*(a*lam N)=_; ring
  have next : u≤Y := by
    have i := mul_le_mul_of_nonneg_right lamBig a0
    rw [mul_comm (lam N) a,←H] at i
    apply le_of_mul_le_mul_left _ Cp
    have b := mul_le_mul_of_nonneg_left uU C0
    nlinarith only [YL,i,b]
  have A64 : 64*C≤a := (le_max_left _ _).trans ((le_max_right (C*old) _).trans aBig)
  have wide : 64≤e := by
    have Hlb := le_mul_of_one_le_right a0 g.2.1
    rw [←H] at Hlb
    have C64 : (64:ℝ)≤Y := le_of_mul_le_mul_left (by linarith only [A64,Hlb,YL]) Cp
    have yEq : Y=(e:ℝ)*log 2 := by dsimp only [Y,levelY];rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have ep := mul_le_mul_of_nonneg_left (show log 2≤1 by linarith only [log2]) (Nat.cast_nonneg e)
    exact_mod_cast (show (64:ℝ)≤(e:ℝ) by linarith only [C64,yEq,ep])
  have la : lam N≤a := by
    rw [pow_one] at short
    exact g.2.2.1.trans short
  have target : Y≤u^4 := by
    have b := mul_le_mul_of_nonneg_left la (sq_nonneg a)
    rw [←W] at b
    have top := mul_le_mul_of_nonneg_left b C0
    have fourth := pow_le_pow_left₀ a0 uL 4
    have a5 : C^5≤a := (le_max_right _ _).trans ((le_max_right (C*old) _).trans aBig)
    have enough := mul_le_mul_of_nonneg_right a5 (pow_nonneg a0 3)
    apply le_of_mul_le_mul_left _ (pow_pos Cp 4)
    have wide := mul_le_mul_of_nonneg_left (YU.trans top) (pow_nonneg C0 4)
    nlinarith only [wide,enough,fourth]
  have lo : old≤u := by
    apply le_of_mul_le_mul_left _ Cp
    exact ((le_max_left _ _).trans aBig).trans uL
  obtain ⟨u2,_,cheap⟩ := shape u ((le_max_right T u₀).trans lo)
  obtain ⟨bL,bU,bP⟩ := TiltedPhysicalPrefix.saddleAt e wide u2 cheap next
  change 3/4≤β at bL
  have bH : 1/2≤β := by linarith only [bL]
  exact ⟨wide,(le_max_left T u₀).trans lo,next,target,bL,bU,
    (DyadicSaddle.steep e wide u β u2 bH bU bP).1⟩

/-- All the internal main cutoffs, including the terminal power of
two, have the same H-to-W range. -/
theorem mainAlphabet : ∀ᶠ N : ℕ in atTop,∀e : ℕ,
    FifthWindowCase.baseBits N≤e → e≤FifthWindowCase.firstBits N →
    H N≤2*levelY e ∧ levelY e≤ShortDescent.work N := by
  filter_upwards [MainInternalRational.terminalLog,FifthChildAlgebra.actualRanges,geometry] with N bottom top geo
  intro e lo hi
  have lower := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr lo : (FifthWindowCase.baseBits N:ℝ)≤e)
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  have upper := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (e:ℝ)≤FifthWindowCase.firstBits N)
    (log_nonneg (by norm_num : (1:ℝ)≤2))
  have h0 : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans geo.1) _) (zero_le_one.trans geo.2.1)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at bottom
  unfold levelY
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  exact ⟨by linarith only [bottom,lower,h0],upper.trans top.firstHigh⟩

def printedMeshCost (N : ℕ) (Cg d : ℝ) :=
  10*B N*log (D N)+log (Cg*d)+2*(D N)^(1/6:ℝ)*(lam N)^2

/-- The literal original geometric mesh sits in the permitted
Hildebrand--Tenenbaum relative-width window at all comparable
degrees. The factor-of-two floor allowances are included. -/
theorem printedMeshRange (C Cg : ℝ) (C1 : 1≤C) (Cg1 : 1≤Cg) :
    ∀ᶠ N : ℕ in atTop,∀ (d u r : ℝ),
    1≤d → d≤C*(D N)^(1/3:ℝ) →
    (D N)^(1/3:ℝ)≤C*u → u≤C*(D N)^(1/3:ℝ) →
    exp (-(printedMeshCost N Cg d))/4≤r → r≤2*exp (-(printedMeshCost N Cg d)) →
    exp (-(TiltedLimits.eta u))≤r ∧ r≤1/u := by
  have C0 := zero_le_one.trans C1
  have Cp := zero_lt_one.trans_le C1
  have gp := zero_lt_one.trans_le Cg1
  filter_upwards [geometry,IntegerInputScales.bits,Dtop.eventually_ge_atTop 2,
    Ltop.eventually_ge_atTop (max 1 (log (Cg*C))),
    ShortDescent.logarithmBudget (5200*C) (by positivity) 4 (by norm_num : (0:ℝ)<1/30)]
    with N g bits D2 large charge
  intro d u r d1 dU low high left right
  let a := (D N)^(1/3:ℝ)
  let l := L N
  let b := (D N)^(1/6:ℝ)
  let cost := printedMeshCost N Cg d
  have ap : 0<a := rpow_pos_of_pos (zero_lt_one.trans_le g.1) _
  have dp := zero_lt_one.trans_le g.1
  have up : 0<u := pos_of_mul_pos_right (ap.trans_le low) C0
  have l1 : 1≤l := (le_max_left _ _).trans large
  have l0 := zero_le_one.trans l1
  have b1 : 1≤b := one_le_rpow g.1 (by norm_num)
  have b0 := zero_le_one.trans b1
  have logD := log_nonneg g.1
  have lD : log (D N)≤l := log_le_log dp (by change D N≤2*D N;linarith only [dp])
  have wide : l≤2*log (D N) := by
    change log (2*D N)≤_
    rw [log_mul (by norm_num) dp.ne']
    linarith only [log_le_log (by norm_num : (0:ℝ)<2) D2]
  have la : log a≤l := by
    change log ((D N)^(1/3:ℝ))≤l
    rw [log_rpow dp]
    linarith only [lD,logD]
  have cg : log (Cg*d)≤2*l := by
    have dp' := zero_lt_one.trans_le d1
    have highd := log_le_log (mul_pos gp dp') (mul_le_mul_of_nonneg_left dU gp.le)
    rw [←mul_assoc,log_mul (mul_pos gp Cp).ne' ap.ne'] at highd
    linarith only [highd,la,(le_max_right (1:ℝ) (log (Cg*C))).trans large]
  have logCp : log C≤l := (log_le_log Cp (le_mul_of_one_le_left Cp.le Cg1)).trans
    ((le_max_right (1:ℝ) (log (Cg*C))).trans large)
  have costLower : log (2*u)≤cost := by
    have highu := log_le_log up high
    rw [log_mul Cp.ne' ap.ne'] at highu
    rw [log_mul (by norm_num) up.ne']
    have three : log u+log 2≤3*l := by
      linarith only [highu,logCp,la,l1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have B1 : 1≤B N := one_le_pow₀ (n := 3)
      (by linarith only [(Nat.cast_nonneg N.size.size : (0:ℝ)≤N.size.size)])
    have p := mul_le_mul_of_nonneg_right B1 logD
    have cnon : 0≤log (Cg*d) := log_nonneg (one_le_mul_of_one_le_of_one_le Cg1 d1)
    have th : 0≤2*b*(lam N)^2 := mul_nonneg (mul_nonneg (by norm_num) b0) (sq_nonneg _)
    change _≤10*B N*log (D N)+log (Cg*d)+2*b*(lam N)^2
    nlinarith only [three,wide,p,cnon,th,logD]
  have upperCost : cost+log 4≤5200*l^4*b := by
    have bLog := mul_le_mul bits lD logD (mul_nonneg (by norm_num : (0:ℝ)≤512) (pow_nonneg l0 3))
    change B N*log (D N)≤512*l^3*l at bLog
    have eL := pow_le_pow_left₀ (zero_le_one.trans g.2.1) g.2.2.1 2
    have th := mul_le_mul_of_nonneg_left eL b0
    have four := pow_le_pow_right₀ l1 (by decide : 2≤4)
    have th' := mul_le_mul_of_nonneg_left four b0
    have fan := le_self_pow₀ l1 (by decide : 4≠0)
    have one := mul_le_mul_of_nonneg_right b1 (pow_nonneg l0 4)
    have p := one_le_pow₀ (n := 4) l1
    change 10*B N*log (D N)+log (Cg*d)+2*b*(lam N)^2+log 4≤_
    nlinarith only [bLog,cg,th,th',fan,one,p,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have paid := mul_le_mul_of_nonneg_right charge b0
  change 5200*C*l^4*b≤(D N)^(1/30:ℝ)*(D N)^(1/6:ℝ) at paid
  rw [←rpow_add dp,show (1/30:ℝ)+1/6=1/5 by norm_num] at paid
  have threshold : (D N)^(1/5:ℝ)≤C*TiltedLimits.eta u := by
    have number := rpow_le_rpow ap.le low (by norm_num : (0:ℝ)≤3/5)
    change a^(3/5:ℝ)≤(C*u)^(3/5:ℝ) at number
    have eq : a^(3/5:ℝ)=(D N)^(1/5:ℝ) := by dsimp only [a];rw [←rpow_mul dp.le];norm_num
    rw [eq,mul_rpow C0 up.le] at number
    have cap := rpow_le_rpow_of_exponent_le C1 (by norm_num : (3/5:ℝ)≤1)
    rw [rpow_one] at cap
    exact number.trans (mul_le_mul_of_nonneg_right cap (rpow_nonneg up.le _))
  have costTop : cost+log 4≤TiltedLimits.eta u := by
    apply le_of_mul_le_mul_left _ Cp
    have pay := mul_le_mul_of_nonneg_left upperCost C0
    nlinarith only [pay,paid,threshold]
  refine ⟨le_trans ?_ left,right.trans ?_⟩
  · rw [←exp_log (by norm_num : (0:ℝ)<4),←exp_sub,exp_le_exp]
    linarith only [costTop]
  · apply (le_div_iff₀ up).mpr
    have h := exp_le_exp.mpr costLower
    rw [exp_log (mul_pos (by norm_num) up)] at h
    rw [exp_neg,←div_eq_mul_inv,div_mul_eq_mul_div,div_le_one (exp_pos _)]
    exact h

/-- Even the lowest active octave supplies the scalar readiness
guards. The determinant's logarithm and the complete parent's
logarithm are measured in the current alphabet. -/
theorem bandRoom (C : ℝ) (C1 : 1≤C) (P₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀(e h K P len : ℕ),H N≤C*levelY e →
    0<h → h≤N → 0<K → 2^e≤P → 0<len →
    log (K:ℝ)≤C*levelY e → log ((2*P:ℕ):ℝ)≤C*levelY e →
    (D N)^(1/3:ℝ)*levelY e≤C*log (len:ℝ) →
    P₀≤P ∧ log (h:ℝ)≤(P:ℝ)/8 ∧ 2*(K*(2*P))≤len := by
  have top := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  let threshold := max (8*C) (max (C*(P₀:ℝ)) (C*(2*C+1)))
  have Cp := zero_lt_one.trans_le C1
  have C0 := Cp.le
  filter_upwards [geometry,top.eventually_ge_atTop threshold,InputDegreeScale.logTop.eventually_ge_atTop 1]
    with N g big logN
  intro e h K P len yh hp hn kp yP lp kCost pCost long
  let Y := levelY e
  let a := (D N)^(1/3:ℝ)
  have hp' : 0<H N := mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le g.1) _) (zero_lt_one.trans_le g.2.1)
  have Yp : 0<Y := pos_of_mul_pos_right (hp'.trans_le yh) C0
  have Pr : 0<(P:ℝ) := Nat.cast_pos.mpr ((Nat.pow_pos (by decide : 0<(2:ℕ))).trans_le yP)
  have Yr : exp Y=(((2^e:ℕ):ℝ)) := exp_log (Nat.cast_pos.mpr (Nat.pow_pos (by decide)))
  have py : exp Y≤(P:ℝ) := Yr ▸ Nat.cast_le.mpr yP
  have a8 : 8*C≤a := (le_max_left _ _).trans big
  have aP : C*(P₀:ℝ)≤a := (le_max_left (C*(P₀:ℝ)) _).trans ((le_max_right (8*C) _).trans big)
  have aLong : C*(2*C+1)≤a := (le_max_right (C*(P₀:ℝ)) _).trans ((le_max_right (8*C) _).trans big)
  have aH : a≤H N := le_mul_of_one_le_right (rpow_nonneg (zero_le_one.trans g.1) _) g.2.1
  have pl : (P₀:ℝ)≤Y := le_of_mul_le_mul_left (aP.trans (aH.trans yh)) Cp
  have expY := add_one_le_exp Y
  have enough := mul_le_mul_of_nonneg_right a8 (zero_le_one.trans g.2.1)
  change (8*C)*lam N≤H N at enough
  have Ylarge : 8*lam N≤Y := le_of_mul_le_mul_left (by nlinarith only [enough,yh]) Cp
  have hspace : log (h:ℝ)≤(P:ℝ)/8 := by
    have grow : 8*log (N:ℝ)≤exp Y := by
      apply (log_le_iff_le_exp (by linarith only [logN] : (0:ℝ)<8*log (N:ℝ))).mp
      rw [log_mul (by norm_num) (by linarith only [logN] : log (N:ℝ)≠0)]
      change log (8:ℝ)+lam N≤Y
      linarith only [Ylarge,g.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
    have hl := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn)
    linarith only [hl,grow,py]
  have sizeK : (2:ℝ)*(K:ℝ)*((2*P:ℕ):ℝ)≤len := by
    have Kr : 0<(K:ℝ) := Nat.cast_pos.mpr kp
    have Dr : 0<((2*P:ℕ):ℝ) := by push_cast; positivity
    have x := mul_pos (by norm_num : (0:ℝ)<2) Kr
    apply (log_le_log_iff (mul_pos x Dr) (Nat.cast_pos.mpr lp)).mp
    rw [log_mul x.ne' Dr.ne',log_mul (by norm_num) Kr.ne']
    have time := mul_le_mul_of_nonneg_right aLong Yp.le
    have minutes : (2*C+1)*Y≤log (len:ℝ) := le_of_mul_le_mul_left (by
      nlinarith only [time,long]) Cp
    linarith only [minutes,kCost,pCost,Ylarge,g.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have p0 : P₀≤P := by exact_mod_cast (show (P₀:ℝ)≤P by linarith only [pl,expY,py])
  have finish : 2*K*(2*P)≤len := by exact_mod_cast sizeK
  exact ⟨p0,hspace,mul_assoc 2 K (2*P) ▸ finish⟩

/-- A physical ordinary phase uses v=u. For a complete octave, v is
the divided index at its actual parent, between u and 2u. Both exhibit
the scalar row guards and the original local score guards. -/
theorem phaseCalibration (C ρ Cg : ℝ) (C1 : 1≤C) (ρ0 : 0≤ρ) (Cg1 : 1≤Cg) :
    ∃J : ℝ,0≤J ∧ ∀ T T₀ : ℝ,∀ᶠ N : ℕ in atTop,∀(e x len p : ℕ) (u G d : ℝ),
    (D N)^(1/3:ℝ)≤C*u → u≤C*(D N)^(1/3:ℝ) →
    H N≤C*levelY e → levelY e≤C*ShortDescent.work N →
    1≤d → d≤C*(D N)^(1/3:ℝ) → log G≤C*levelY e →
    exp (-(printedMeshCost N Cg d))/4≤(len:ℝ)/x →
    (len:ℝ)/x≤2*exp (-(printedMeshCost N Cg d)) →
    let v := FixedContentBand.index e x p
    u≤v → v≤2*u →
    let z := IntegerPhaseDenominator.z N
    let γ := tilt e u
    64≤e ∧ Prices N e u C ρ J ∧
    AllAnglePointCount.Parameters T G γ e x p ∧
    SignedPhysicalScore.Scale T₀ (ScaleUnitSieve.tau z) e x len z
      (IntegerPhaseDenominator.ν N) (IntegerPhaseDenominator.U N ρ) p ∧
    1/2≤FixedContentBand.beta e x p ∧ FixedContentBand.beta e x p≤1 ∧
      1-FixedContentBand.beta e x p≤maxTilt C/u := by
  obtain ⟨J,J0,prices⟩ := across C ρ C1 ρ0
  have C2 : 1≤2*C := by linarith only [C1]
  refine ⟨J,J0,?_⟩
  intro T T₀
  filter_upwards [prices,saddleScale (2*C) (max T T₀) C2,printedMeshRange (2*C) Cg C2 Cg1,geometry]
    with N num saddle wid g
  intro e x len p u G d uL uU YL YU dL dU Glog rL rU v uv vu z γ
  let Y := levelY e
  let a := (D N)^(1/3:ℝ)
  have core := num e u uL uU YL
  have C0 := zero_le_one.trans C1
  have a0 : 0≤a := rpow_nonneg (zero_le_one.trans g.1) _
  have u8 := core.comparable.u8
  have up : 0<u := by linarith only [u8]
  have vp := up.trans_le uv
  have Yp : 0<Y := pos_of_mul_pos_right ((mul_pos (rpow_pos_of_pos (zero_lt_one.trans_le g.1) _)
    (zero_lt_one.trans_le g.2.1) : 0<H N).trans_le YL) C0
  have lv : a≤(2*C)*v := uL.trans ((mul_le_mul_of_nonneg_left uv C0).trans
    (mul_le_mul_of_nonneg_right (by linarith only [C1] : C≤2*C) vp.le))
  have hv : v≤(2*C)*a := vu.trans ((mul_le_mul_of_nonneg_left uU (by norm_num : (0:ℝ)≤2)).trans_eq
    (by ring))
  have Hy : H N≤(2*C)*Y := YL.trans (mul_le_mul_of_nonneg_right (by linarith only [C1] : C≤2*C) Yp.le)
  have W0 : 0≤ShortDescent.work N := mul_nonneg a0
    (mul_nonneg a0 (zero_le_one.trans g.2.1))
  have yH := YU.trans (mul_le_mul_of_nonneg_right (by linarith only [C1] : C≤2*C) W0)
  obtain ⟨wide,old,vY,Yv,bL,bU,steep⟩ := saddle e v lv hv Hy yH
  have eq : v*Y=log ((x:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
  change 3/4≤SmoothRatios.saddle e (v*Y) at bL
  change SmoothRatios.saddle e (v*Y)≤1 at bU
  change (1-SmoothRatios.saddle e (v*Y))*Y≤32*TiltedPrimeBand.L v at steep
  rw [eq] at bL bU steep
  have loguv : TiltedPrimeBand.L u≤TiltedPrimeBand.L v :=
    log_le_log (mul_pos (by norm_num) up) (mul_le_mul_of_nonneg_left uv (by norm_num))
  have Lu0 : 0≤TiltedPrimeBand.L u := log_nonneg (by linarith only [u8] : (1:ℝ)≤8*u)
  have logvu : TiltedPrimeBand.L v≤2*TiltedPrimeBand.L u := by
    have i := log_le_log (mul_pos (by norm_num) vp) (mul_le_mul_of_nonneg_left vu (by norm_num : (0:ℝ)≤8))
    change log (8*v)≤log (8*(2*u)) at i
    rw [show 8*(2*u)=2*(8*u) by ring,log_mul (by norm_num) (mul_pos (by norm_num) up).ne'] at i
    have b := log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [u8] : 2≤8*u)
    change TiltedPrimeBand.L v≤log 2+TiltedPrimeBand.L u at i
    change log 2≤TiltedPrimeBand.L u at b
    linarith only [i,b]
  have main : 1-FixedContentBand.beta e x p≤γ := by
    apply le_of_mul_le_mul_right _ Yp
    have eγ : γ*Y=64*TiltedPrimeBand.L u := div_mul_cancel₀ _ Yp.ne'
    change (1-FixedContentBand.beta e x p)*Y≤32*TiltedPrimeBand.L v at steep
    linarith only [steep,logvu,eγ]
  have powers := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Lu0 loguv 5) Yp.le
  have expRoom : log ((IntegerPhaseDenominator.U N ρ*
      max (z^IntegerPhaseDenominator.ν N) (2^e):ℕ):ℝ)≤Y*(TiltedPrimeBand.L v)^5 := by
    have b := core.room
    have c := mul_nonneg Yp.le (pow_nonneg (Lu0.trans loguv) 5)
    linarith only [b,powers,c]
  have dU' : d≤(2*C)*a := dU.trans (mul_le_mul_of_nonneg_right (by linarith only [C1] : C≤2*C) a0)
  obtain ⟨less,more⟩ := wid d v ((len:ℝ)/x) dL dU' lv hv rL rU
  have Gbound := core.shift G Glog
  have gb : log G≤Y*(TiltedPrimeBand.L v)^5/2 := by linarith only [Gbound,powers]
  have tail : -(FixedContentBand.beta e x p)≤ -1+ScaleUnitSieve.tau z := by
    linarith only [main.trans core.scoreTilt]
  exact ⟨wide,core,⟨(le_max_left T T₀).trans old,vY,Yv,gb,main⟩,
    ⟨(le_max_right T T₀).trans old,vY,Yv,less,more,expRoom,tail⟩,
    by simpa only [FixedContentBand.beta] using (by linarith only [bL] :
      1/2≤SmoothRatios.saddle e (log ((x:ℝ)/p))),bU,main.trans core.tiltBound⟩

theorem bandIndices {e x P p : ℕ} (xp : 0<x) (Pp : 0<P)
    (pp : p∈CompleteBandMoment.band P) (Y1 : 1≤levelY e)
    (u1 : 1≤FixedContentBand.index e x (2*P)) :
    let u := FixedContentBand.index e x (2*P)
    let v := FixedContentBand.index e x p
    u≤v ∧ v≤2*u := by
  intro u v
  let Y := levelY e
  have Yp := zero_lt_one.trans_le Y1
  obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp pp).1
  have P2 : 0<((2*P:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by decide) Pp)
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr (Pp.trans lo)
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have ue : u*Y=log ((x:ℝ)/((2*P:ℕ):ℝ)) := div_mul_cancel₀ _ Yp.ne'
  have ve : v*Y=log ((x:ℝ)/p) := div_mul_cancel₀ _ Yp.ne'
  rw [log_div xr.ne' P2.ne'] at ue
  rw [log_div xr.ne' pr.ne'] at ve
  constructor
  · apply le_of_mul_le_mul_right _ Yp
    have l := log_le_log pr (Nat.cast_le.mpr hi)
    linarith only [ue,ve,l]
  · apply le_of_mul_le_mul_right _ Yp
    have ln := log_le_log P2 (Nat.cast_le.mpr (Nat.mul_le_mul_left 2 lo.le : 2*P≤2*p))
    push_cast at ln ue
    change log (2*(P:ℝ))≤log (2*(p:ℝ)) at ln
    rw [log_mul (by norm_num) pr.ne'] at ln
    have b : 1≤u*Y := one_le_mul_of_one_le_of_one_le u1 Y1
    linarith only [ue,ve,ln,b,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),mul_assoc (2:ℝ) u Y]

end OriginalUniformSignedScales

#print axioms OriginalUniformSignedScales.across
#print axioms OriginalUniformSignedScales.saddleScale
#print axioms OriginalUniformSignedScales.mainAlphabet
#print axioms OriginalUniformSignedScales.printedMeshRange
#print axioms OriginalUniformSignedScales.bandRoom
#print axioms OriginalUniformSignedScales.phaseCalibration
#print axioms OriginalUniformSignedScales.bandIndices
