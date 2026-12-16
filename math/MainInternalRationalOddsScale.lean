module

public import MainInternalSharpQuota
public import FifthSharpDensity

@[expose] public section

/-! Astra 6.2. Sharp rational saddle indices at all high and low internal requests. -/
noncomputable section
namespace MainInternalRationalOddsScale
open Filter Real Finset IntegerInputScales FifthWindowCase FifthIncoming FifthIncomingNormalization
open MainInternalRational FifthOwnRationalPopulation
open scoped Topology Classical
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def high (N e : ℕ) : Prop := ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e
def ratio (N e : ℕ) : ℝ := if high N e then 13159932/10000000000 else 11765814/10000000000

theorem actual : ∀ᶠ N : ℕ in atTop,∀e : ℕ,baseBits N≤e → e≤firstBits N →
    axis N (internalWidth N e)≤ratio N e*rootScale N := by
  filter_upwards [MainInternalSharpQuota.bounds,FifthChildAlgebra.actualRanges,
    scaleTop.eventually_ge_atTop 1000000000000000000000000,timeTop.eventually_ge_atTop 1000000000000,
    (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually (gt_mem_nhds (by norm_num : (83/100:ℝ)<1)),
    MainInternalRational.windows,baseTop.eventually_ge_atTop 32] with N fine ranges aBig timeBig timeUpper wins bot
  intro e elo ehi
  let a:=rootScale N
  let W:=workScale N
  let V:=internalWidth N e
  let z:=numeratorEnd (M N) V
  let t:=(timeBits N:ℝ)*log 2
  let E:=(e:ℝ)*log 2
  let B:=(baseBits N:ℝ)*log 2
  let L:=log (y N:ℝ)
  change (1000000000000000000000000:ℝ)≤a at aBig
  have height : log (M N:ℝ)≤(1204819277111/1000000000000:ℝ)*W := fine.height
  have ap : 0<a := by linarith only [aBig]
  have hp : 0<H N := by linarith only [timeBig]
  have tU : t≤H N := by
    have z : t/H N<1 := by simpa only [t,timeBits,mainDegree,Nat.cast_mul] using timeUpper
    simpa using ((div_lt_iff₀ hp).mp z).le
  have t0 : 0≤t := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have hScale : (1000000000000000000000000:ℝ)*H N≤W := mul_le_mul_of_nonneg_right aBig hp.le
  have l0 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have l1 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have bnd := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)).le l0
  change B≤_ at bnd
  have Bup : B≤2*H N := by dsimp only [t] at tU;linarith only [bnd,tU,l1,timeBig]
  have vl := widthRange elo ehi
  have v32 := bot.trans vl.1
  have Vp : 0<(V:ℝ) := Nat.cast_pos.mpr ((by decide : 0<32).trans_le v32)
  have win := wins V v32 vl.2
  have zpos : 0<z := win.positive
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr zpos
  have zm : z≤M N*V := Nat.div_le_self _ _
  have Mp : 0<(M N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun eq=>by rw [eq,zero_mul] at zm;omega))
  have zx := log_le_log zp (Nat.cast_le.mpr zm)
  rw [Nat.cast_mul,log_mul Mp.ne' Vp.ne'] at zx
  have width : log (V:ℝ)≤(5001/10000:ℝ)*E+(5099/10000:ℝ)*B+log 2 := by
    have w : 10000*boxBits e (baseBits N)≤5001*e+5099*baseBits N+10000 := by unfold boxBits;omega
    have rw' : (10000:ℝ)*(boxBits e (baseBits N):ℝ)≤5001*(e:ℝ)+5099*(baseBits N:ℝ)+10000 := by exact_mod_cast w
    have m:=mul_le_mul_of_nonneg_right rw' l0
    change log (((2^boxBits e (baseBits N):ℕ):ℝ))≤_
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    dsimp only [E,B];linarith only [m]
  have Ylow : (102399999999/100000000:ℝ)*H N≤L := by
    have ceil := mul_le_mul_of_nonneg_right (Nat.le_ceil ((1024:ℝ)*timeBits N/(83/100))) l0
    have tL := fine.timeLow
    dsimp only [L,y,rationalCutoff]
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
    change _≤(rationalBits N:ℝ)*log 2 at ceil
    linarith only [ceil,tL,hp]
  have yPos : 0<L := by linarith only [Ylow,hp]
  have coarse := mul_le_mul_of_nonneg_left Ylow ap.le
  change a*((102399999999/100000000:ℝ)*H N)≤a*L at coarse
  have id : a*((102399999999/100000000:ℝ)*H N)=(102399999999/100000000:ℝ)*W := by dsimp only [W,workScale,a];ring
  rw [id] at coarse
  change log (z:ℝ)/L≤_
  apply (div_le_iff₀ yPos).mpr
  by_cases hg : high N e
  · rw [ratio,if_pos hg]
    have θ : thetaTop N=61/50 := if_pos ranges.originalTop
    let T := ((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(61/50)
    have bound : (firstBits N:ℝ)*log 2≤(28545825/100000000:ℝ)*W := by
      have ip : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
      have im : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
      have inc:=mul_le_mul_of_nonneg_right im t0
      have tn : 0≤T := div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg ip (Nat.cast_nonneg _))) (by norm_num)
      have c := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one tn).le l0
      have top := fine.top
      have fi : firstBits N=max (baseBits N) ⌈T⌉₊ := by simp only [firstBits,θ,T]
      rw [fi,Nat.cast_max,max_mul_of_nonneg _ _ l0]
      apply max_le
      · change B≤_;linarith only [Bup,hScale,timeBig]
      · dsimp only [T] at c ⊢
        dsimp only [t,B,W] at *
        linarith only [c,top,hScale,inc,Bup,tU,l1,timeBig]
    have elev : E≤(firstBits N:ℝ)*log 2 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ehi) l0
    dsimp only [a,W] at *
    linarith only [coarse,zx,width,height,bound,elev,Bup,hScale,l1,timeBig]
  · rw [ratio,if_neg hg]
    have sx : sqrt (mainDegree N:ℝ)≤a/10000000000-1 := by
      apply (sqrt_le_iff).mpr
      constructor
      · linarith only [aBig]
      · have Hx:=mul_nonneg (show 0≤a-1000000000000000000000000 by linarith only [aBig]) (show 0≤a/100000000000000000000-1 by linarith only [aBig])
        have d:=fine.degreeHigh
        change (mainDegree N:ℝ)≤(8300000000001/10000000000000:ℝ)*a at d
        nlinarith only [Hx,d,aBig]
    have cp : (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)≤a/10000000000 := by
      linarith only [sx,(Nat.ceil_lt_add_one (sqrt_nonneg (mainDegree N:ℝ))).le]
    have bound := mul_le_mul cp tU t0 (by linarith only [ap] : 0≤a/10000000000)
    have elev := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_not_gt hg) : (e:ℝ)≤((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)) l0
    rw [Nat.cast_mul,mul_assoc] at elev
    change E≤(⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)*t at elev
    dsimp only [a,W,workScale] at *
    linarith only [coarse,zx,width,height,bound,elev,Bup,hScale,l1,timeBig]

end MainInternalRationalOddsScale
#print axioms MainInternalRationalOddsScale.actual
