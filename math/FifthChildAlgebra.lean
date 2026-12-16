module

public import FifthSourcePositiveRows
public import FifthOwnRationalPopulation
public import FifthChildRationalPopulation

@[expose] public section

/-! Astra 6.2. Algebraic parameters of the actual first untagged child.
Both schedules take the high step at this child. -/
noncomputable section
namespace FifthChildAlgebra
open Filter Real Finset IntegerInputScales FifthWindowCase
open scoped Classical Topology BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def secondBits (N : ℕ) := ShortDescent.proposed N (firstBits N) (61/50)
def cutoff (N : ℕ) := 2^secondBits N
def slopeScale (N : ℕ) := ShortDescent.scale N
abbrev W := ShortDescent.work
def firstLog (N : ℕ) : ℝ := (firstBits N:ℝ)*log 2
def secondLog (N : ℕ) : ℝ := (secondBits N:ℝ)*log 2

/-- The original and the shortened test both select the same high step at
the top and at the first child. The cutoff bounds are in input work units. -/
structure Ranges (N : ℕ) : Prop where
  firstLow : W N/16≤firstLog N
  firstHigh : firstLog N≤W N
  originalTop : ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<topBits N
  originalChild : ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<firstBits N
  shortenedTop : ShortDescent.boundary N<topBits N
  shortenedChild : ShortDescent.boundary N<firstBits N
  nextLow : W N/64≤secondLog N
  nextRatio : (2/5:ℝ)*firstLog N≤secondLog N
  nextHigh : secondLog N≤W N
  bits : 64≤secondBits N
  widthLow : W N/32≤log (childV N:ℝ)
  widthHigh : childV N≤parentV N

private theorem logTwoBound : log 2≤1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem actualRanges : ∀ᶠ N : ℕ in atTop,Ranges N := by
  have degree := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have time := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [FifthOwnRationalPopulation.mainRanges,degree,time,geometry,
    grows.eventually_ge_atTop 10000,InputDegreeScale.sizeTop.eventually_ge_atTop (2^63),
    eventually_gt_atTop (0:ℕ)] with N param deg time geo spread bits np
  let S := slopeScale N
  let E := (topBits N:ℝ)*log 2
  let E₁ := firstLog N
  let E₂ := secondLog N
  let T := (timeBits N:ℝ)*log 2
  let B := (baseBits N:ℝ)*log 2
  let Hn := H N
  let Wn := W N
  have L2 : 0<log 2 := log_pos (by norm_num)
  have Sp : 0<S := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have Slarge : 10000≤S := spread
  have H1 : 1≤Hn := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Hpos : 0<Hn := zero_lt_one.trans_le H1
  have Wbig : 10000*Hn≤Wn := mul_le_mul_of_nonneg_right Slarge Hpos.le
  have ELo : (3/5:ℝ)*Wn≤E := param.1
  have Ehi : E≤(4/5:ℝ)*Wn := param.2.1
  have Ep : 0<E := by linarith only [ELo,Wbig,H1]
  have Tp : 0<timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have T0 : 0≤T := mul_nonneg (Nat.cast_nonneg _) L2.le
  have TU : T≤Hn := by
    have a : T/Hn<1 := by simpa only [T,Hn,timeBits,Nat.cast_mul,mainDegree] using time
    simpa only [one_mul] using ((div_lt_iff₀ Hpos).mp a).le
  have B0 : 0≤B := mul_nonneg (Nat.cast_nonneg _) L2.le
  have I0 : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]

  have θlo : (61/50:ℝ)≤thetaTop N := by unfold thetaTop;split <;> norm_num
  have θhi : thetaTop N≤(69/20:ℝ) := by unfold thetaTop;split <;> norm_num
  let u := ((5001/10000:ℝ)*topBits N+(5099/10000:ℝ)*baseBits N+
    FifthWindowCase.interior*timeBits N)/thetaTop N

  have shifted : u*log 2=((5001/10000:ℝ)*E+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/thetaTop N := by
    dsimp only [u,E,B,T];ring
  have rounded : u*log 2≤E₁ := by
    apply mul_le_mul_of_nonneg_right _ L2.le
    exact (Nat.le_ceil u).trans (Nat.cast_le.mpr (le_max_right _ _))
  have firstLo : Wn/16≤E₁ := by
    rw [shifted] at rounded
    have c := mul_nonneg I0 T0
    have a := mul_nonneg (by norm_num : (0:ℝ)≤5099/10000) B0
    have low : Wn/16≤((5001/10000:ℝ)*E+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/thetaTop N := by
      apply (le_div_iff₀ ((by norm_num : (0:ℝ)<61/50).trans_le θlo)).mpr
      have t := mul_le_mul_of_nonneg_left θhi (show 0≤Wn/16 by linarith only [Wbig,H1])
      nlinarith only [c,a,t,ELo,Wbig,H1]
    exact low.trans rounded
  have SQ0 : (0:ℝ)≤√(mainDegree N:ℝ) := sqrt_nonneg _
  have DL : (mainDegree N:ℝ)≤S := by
    change (mainDegree N:ℝ)/S<1 at deg
    exact (div_lt_one Sp).mp deg |>.le
  have SQ : sqrt (mainDegree N:ℝ)≤S/32-1 := by
    have hp : 0≤S/32-1 := by linarith only [Slarge]
    have a : 10000*S≤S^2 := by nlinarith only [mul_le_mul_of_nonneg_right Slarge Sp.le]
    apply (sqrt_le_iff.mpr ⟨hp,?_⟩)
    nlinarith only [a,DL,Slarge]
  have ceiling : (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)≤S/32 := by
    linarith only [(Nat.ceil_lt_add_one SQ0).le,SQ]
  have stop : ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)*log 2≤Wn/32 := by
    rw [Nat.cast_mul,mul_assoc]
    change (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)*T≤Wn/32
    have b := mul_le_mul ceiling TU T0 (by positivity : 0≤S/32)
    exact b.trans_eq (by change _=S*Hn/32;ring)
  have originalFirst : ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<topBits N := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    apply (mul_lt_mul_iff_left₀ L2).mp
    change _<E
    linarith only [stop,ELo,Wbig,H1]
  have originalNext : ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<firstBits N := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    apply (mul_lt_mul_iff_left₀ L2).mp
    change _<E₁
    linarith only [stop,firstLo,Wbig,H1]
  have mb : 64≤N.size.size := by
    have h := Nat.lt_size.mpr bits
    omega
  have shift : (ShortDescent.boundary N:ℝ)*log 2≤Wn/32 := by
    unfold ShortDescent.boundary
    rw [Nat.cast_max,max_mul_of_nonneg _ _ L2.le]
    apply max_le
    · rw [Nat.cast_mul,mul_assoc]
      change 100*T≤Wn/32
      linarith only [Wbig,TU,H1]
    · have denominator : (64:ℝ)≤N.size.size := Nat.cast_le.mpr mb

      have md := (Nat.cast_le.mpr (Nat.div_mul_le_self (topBits N) N.size.size) :
        (((topBits N/N.size.size)*N.size.size:ℕ):ℝ)≤topBits N)
      rw [Nat.cast_mul] at md
      have h := mul_le_mul_of_nonneg_right md L2.le
      change _≤E at h
      have a := mul_le_mul_of_nonneg_right denominator
        (mul_nonneg (Nat.cast_nonneg (topBits N/N.size.size)) L2.le)
      nlinarith only [h,a,Ehi,Wbig,H1]
  have shortFirst : ShortDescent.boundary N<topBits N := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    apply (mul_lt_mul_iff_left₀ L2).mp
    change _<E
    linarith only [shift,ELo,Wbig,H1]
  have shortNext : ShortDescent.boundary N<firstBits N := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    apply (mul_lt_mul_iff_left₀ L2).mp
    change _<E₁
    linarith only [shift,firstLo,Wbig,H1]
  have hfirst : ShortDescent.high N (topBits N)=firstBits N := by
    simp only [ShortDescent.high,if_pos shortFirst,firstBits,thetaTop,if_pos originalFirst,ShortDescent.proposed]
  have hnext : ShortDescent.high N (firstBits N)=secondBits N := by
    simp only [ShortDescent.high,if_pos shortNext,secondBits]
  have firstHalf := mul_le_mul_of_nonneg_right (ShortDescent.highHalf N (topBits N) Tp shortFirst) L2.le
  have secondHalf := mul_le_mul_of_nonneg_right (ShortDescent.highHalf N (firstBits N) Tp shortNext) L2.le
  rw [hfirst] at firstHalf
  rw [hnext] at secondHalf
  rw [div_mul_eq_mul_div] at firstHalf secondHalf
  change E₁≤E/2 at firstHalf
  change E₂≤E₁/2 at secondHalf
  have firstU : E₁≤Wn := by
    linarith only [firstHalf,Ehi,Wbig,H1]
  have secondU : E₂≤Wn := by
    linarith only [secondHalf,firstU,Wbig,H1]
  have nextRatio : (2/5:ℝ)*E₁≤E₂ := by
    let v := ((5001/10000:ℝ)*firstBits N+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(61/50)
    have m : v*log 2≤E₂ := mul_le_mul_of_nonneg_right
      ((Nat.le_ceil v).trans (Nat.cast_le.mpr (le_max_right _ _))) L2.le
    have eq : v*log 2=((5001/10000:ℝ)*E₁+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/(61/50) := by
      dsimp only [v,E₁,firstLog,B,T];ring
    rw [eq] at m
    have a := mul_nonneg I0 T0
    have b := mul_nonneg (by norm_num : (0:ℝ)≤5099/10000) B0
    have e : 0≤E₁ := by linarith only [firstLo,Wbig,H1]
    linarith only [m,e,a,b]
  have nextLower : Wn/64≤E₂ := by linarith only [nextRatio,firstLo,Wbig,H1]
  have bits₂ : 64≤secondBits N := by
    have mult := mul_le_mul_of_nonneg_left logTwoBound (Nat.cast_nonneg (secondBits N) : (0:ℝ)≤_)
    change E₂≤(secondBits N:ℝ)*1 at mult
    exact_mod_cast (show (64:ℝ)≤secondBits N by linarith only [mult,nextLower,Wbig,H1])
  have up : firstBits N≤topBits N := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (mul_le_mul_iff_left₀ L2).mp
    change E₁≤E
    linarith only [firstHalf,Ep]
  have mono : boxBits (firstBits N) (baseBits N)≤boxBits (topBits N) (baseBits N) := by
    unfold boxBits
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ up) _) _)
  have vl := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (widthMargin (firstBits N) (baseBits N)) :
      ((5001*firstBits N:ℕ):ℝ)≤(10000*boxBits (firstBits N) (baseBits N):ℕ)) L2.le
  push_cast at vl
  have logV : log (childV N:ℝ)=(boxBits (firstBits N) (baseBits N):ℝ)*log 2 := by simp [childV,log_pow]
  have vlo : Wn/32≤log (childV N:ℝ) := by
    rw [logV]
    dsimp only [E₁,firstLog] at firstLo
    nlinarith only [firstLo,vl,Wbig,H1]
  exact ⟨firstLo,firstU,originalFirst,originalNext,shortFirst,shortNext,nextLower,nextRatio,secondU,bits₂,vlo,
    Nat.pow_le_pow_right (by decide : 0<2) mono⟩

def index (N x : ℕ) : ℝ := log (x:ℝ)/secondLog N

theorem cutoffLog (N : ℕ) : log (cutoff N:ℝ)=secondLog N := by
  simp [cutoff,secondLog,log_pow]

/-- The actual child cutoff lies in the smooth-saddle regime of every
retained algebraic cell with the fitted input logarithm bounds. -/
theorem saddleIndex : ∀ᶠ N : ℕ in atTop,∀x : ℕ,
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let u := index N x
    let Y := secondLog N
    slopeScale N≤4096*u ∧ u≤256*slopeScale N ∧ u≤Y ∧ Y≤u^4 ∧ u*Y=log x := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have logs := Dtop.eventually (TiltedLimits.polylog 2 1 (by norm_num : (0:ℝ)<1/3))
  filter_upwards [actualRanges,geometry,grows.eventually_ge_atTop (64*4096^4:ℝ),logs] with N schedule g large room
  have bounds : W N/64≤secondLog N ∧ secondLog N≤64*W N := by
    have hi := schedule.nextHigh
    have lo := schedule.nextLow
    constructor
    · exact lo
    · linarith only [lo,hi,log_natCast_nonneg (cutoff N),show secondLog N=log (cutoff N:ℝ) by simp [secondLog,cutoff,log_pow]]
  intro x lower upper u Y
  let d := slopeScale N
  have dp : 0<d := rpow_pos_of_pos (zero_lt_one.trans_le g.1) _
  have lp := zero_lt_one.trans_le g.2.1
  have wp : 0<W N := by change 0<d*(d*lam N);positivity
  have yp : 0<Y := (div_pos wp (by norm_num : (0:ℝ)<64)).trans_le bounds.1
  have id := ShortDescent.workIdentity N (zero_lt_one.trans_le g.1) lp
  change d*W N=log (N:ℝ) at id
  have eq : u*Y=log (x:ℝ) := div_mul_cancel₀ _ yp.ne'
  have uz : 0<u := pos_of_mul_pos_left (by rw [eq];exact (div_pos (by rw [←id];positivity) (by norm_num : (0:ℝ)<64)).trans_le lower) yp.le
  have lb : d≤4096*u := by
    apply le_of_mul_le_mul_right _ wp
    have paid := mul_le_mul_of_nonneg_left bounds.2 uz.le
    change u*Y≤u*(64*W N) at paid
    rw [←eq,←id] at lower
    linarith only [lower,paid]
  have ub : u≤256*d := by
    apply le_of_mul_le_mul_right _ wp
    have paid := mul_le_mul_of_nonneg_left bounds.1 uz.le
    change u*(W N/64)≤u*Y at paid
    rw [←eq,←id] at upper
    linarith only [upper,paid]
  have dl : L N≤TiltedPrimeBand.L (D N) := log_le_log (mul_pos (by norm_num) (zero_lt_one.trans_le g.1)) (by
    change 2*D N≤8*D N; linarith only [g.1])
  rw [pow_one] at room
  have lamSmall : lam N≤d := g.2.2.1.trans ((mul_le_mul_of_nonneg_left dl (by norm_num : (0:ℝ)≤2)).trans room)
  have dBig : (64:ℝ)*4096^4≤d := large
  have dlb := mul_le_mul_of_nonneg_left g.2.1 (sq_nonneg d)
  have dub := mul_le_mul_of_nonneg_left lamSmall (sq_nonneg d)
  have workEq : W N=d^2*lam N := by change d*(d*lam N)=_;ring
  have lowY := bounds.1
  have highY := bounds.2
  rw [workEq] at lowY highY
  have lowD : (16384:ℝ)≤d := by linarith only [dBig]
  have y1 : u≤Y := by
    have high := mul_le_mul_of_nonneg_right lowD dp.le
    change _≤Y at lowY
    linarith only [ub,high,dlb,lowY]
  have y2 : Y≤u^4 := by
    have h₀ := mul_le_mul_of_nonneg_right dBig (pow_nonneg dp.le 3)
    have h₁ := pow_le_pow_left₀ dp.le lb 4
    change Y≤_ at highY
    nlinarith only [highY,dub,h₀,h₁]
  exact ⟨lb,ub,y1,y2,eq⟩

def density (N x : ℕ) : ℝ := SmoothRatios.Ψ (cutoff N) x/x

theorem densityFloor (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x : ℕ,0<x →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    exp (-(2048*H N))≤SmoothRatios.Ψ (cutoff N) x/x := by
  obtain ⟨u₀,law⟩ := eventually_atTop.mp (PhysicalSmoothDensity.fromRH rh)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have room := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [saddleIndex,actualRanges,geometry,grows.eventually_ge_atTop (4096*(max u₀ 2)),
    room,Ltop.eventually_ge_atTop 530] with N ix schedule g large sep ll
  intro x xp xl xh
  let y := cutoff N
  let u := index N x
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  change u≤256*slopeScale N at high
  change 4096*(max u₀ 2)≤slopeScale N at large
  have u2 : 2≤u := by linarith only [large,low,le_max_right u₀ 2]
  have up : 0<u := pos_of_mul_pos_right ((rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)).trans_le low) (by norm_num : (0:ℝ)≤4096)
  have yl : log (y:ℝ)=secondLog N := by
    change log (((2^secondBits N:ℕ):ℝ))=(secondBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have raw := law u (by linarith only [large,low,le_max_left u₀ 2]) (secondBits N) schedule.bits (yl ▸ uy) (yl ▸ yu)
  change |log (SmoothRatios.Ψ y (exp (u*log (y:ℝ)))/exp (u*log (y:ℝ)))+u*log u|≤_ at raw
  rw [yl,eq,exp_log (Nat.cast_pos.mpr xp : 0<(x:ℝ))] at raw
  rw [rpow_one] at sep
  change 4096*slopeScale N≤D N at sep
  have l := log_le_log (mul_pos (by norm_num : (0:ℝ)<8) up) (show 8*u≤2*D N by linarith only [high,sep,up])
  have L0 : 0≤L N := by linarith only [ll]
  have lu : log u≤L N := (log_le_log up (by linarith only [up] : u≤8*u)).trans l
  have ull : log (TiltedPrimeBand.L u)≤L N := by
    have uL : TiltedPrimeBand.L u≤L N := l
    have pos : 0<TiltedPrimeBand.L u := log_pos (by linarith only [u2] : (1:ℝ)<8*u)
    linarith only [log_le_sub_one_of_pos pos,uL]
  have cost := mul_le_mul_of_nonneg_left (show 530+log (TiltedPrimeBand.L u)+log u≤3*L N by linarith only [ll,ull,lu]) up.le
  have work := mul_le_mul high g.2.2.2.1 L0 (mul_nonneg (by norm_num : (0:ℝ)≤256) (rpow_nonneg (zero_le_one.trans g.1) _))
  change u*L N≤256*slopeScale N*(2*lam N) at work
  have Hn : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) (zero_le_one.trans g.2.1)
  have identity : slopeScale N*lam N=H N := rfl
  have floor : -(2048*H N)≤log (SmoothRatios.Ψ y x/x) := by nlinarith only [(abs_le.mp raw).1,cost,work,identity,Hn]
  exact (le_trans (exp_le_exp.mpr floor) (exp_log (div_pos
    (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp))).le)

open ShortDescent (rate scoreCut sieveOrder logarithmBudget meshCost cutoffAtInput unitSize meshRange patternFromRH)

theorem childScoreShifts : ∀ᶠ N : ℕ in atTop,
    (rate N)^2*(L N)^3≤secondLog N ∧
    (sieveOrder N:ℝ)*log (scoreCut N:ℝ)≤secondLog N ∧
    log (scoreCut N:ℝ)≤secondLog N ∧ 64≤secondBits N := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [logarithmBudget 1 (by norm_num) 3 (by norm_num : (0:ℝ)<11/150),
    logarithmBudget 2002 (by norm_num) 2 (by norm_num : (0:ℝ)<61/300),
    actualRanges,geometry,Ltop.eventually_ge_atTop 1,grows.eventually_ge_atTop 128] with N sm big range g ll size
  let a := slopeScale N
  have dp := zero_lt_one.trans_le g.1
  have la := g.2.1
  have ap : 0<a := rpow_pos_of_pos dp _
  have hi : 128≤a := size
  have base := mul_le_mul_of_nonneg_left la (sq_nonneg a)
  have id : W N=a^2*lam N := by change a*(a*lam N)=_;ring
  have m := range.nextLow
  rw [id] at m
  have mult := mul_le_mul_of_nonneg_right hi ap.le
  have fit : a≤secondLog N := by nlinarith only [mult,base,m,ap]
  have inv0 : 1≤rate N := one_le_rpow g.1 (by norm_num)
  have inv := RoundedScoreCutoffs.ceilLog (show 0≤1000*rate N by linarith only [inv0])
  have cost : log (scoreCut N:ℝ)≤1001*rate N := by
    have b := inv.2.2
    change log (scoreCut N:ℝ)≤1000*rate N+log 2 at b
    linarith only [b,inv0,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have order := Nat.ceil_lt_add_one (sq_nonneg (L N))
  change (sieveOrder N:ℝ)<_ at order
  have l2 := one_le_pow₀ (n := 2) ll
  have high : (sieveOrder N:ℝ)≤2*(L N)^2 := by linarith only [order,l2]
  have actual := mul_le_mul high cost (log_natCast_nonneg _) (mul_nonneg (by norm_num : (0:ℝ)≤2) (sq_nonneg _))
  have power := mul_le_mul_of_nonneg_right big (rpow_nonneg dp.le (13/100:ℝ))
  rw [←rpow_add dp,show (61/300:ℝ)+13/100=1/3 by norm_num] at power
  change _≤a at power
  have fit2 : (sieveOrder N:ℝ)*log (scoreCut N:ℝ)≤a := by
    apply actual.trans
    convert power using 1
    dsimp only [rate]
    ring
  have one : 1≤(sieveOrder N:ℝ) := l2.trans (Nat.le_ceil _)
  have line := mul_le_mul_of_nonneg_right one (log_natCast_nonneg (scoreCut N))
  have s := mul_le_mul_of_nonneg_right (by simpa using sm : (L N)^3≤(D N)^(11/150:ℝ))
    (rpow_nonneg dp.le (26/100:ℝ))
  rw [←rpow_add dp,show (11/150:ℝ)+26/100=1/3 by norm_num] at s
  have two : (rate N)^2=(D N)^(26/100:ℝ) := by
    rw [←rpow_natCast];dsimp only [rate];rw [←rpow_mul dp.le];norm_num
  rw [two,mul_comm ((D N)^(26/100:ℝ))]
  exact ⟨s.trans fit,fit2.trans fit,(by simpa only [one_mul] using line.trans (fit2.trans fit)),range.bits⟩


theorem childFullScoreBudget (ρ A : ℝ) (ρ0 : 0≤ρ) (ap : 1≤A) : ∀ᶠ N : ℕ in atTop,
    A*L N*(log (ShortScoreDenominator.U N ρ:ℝ)+4)≤secondLog N := by
  have big : 1≤64*A := by linarith only [ap]
  filter_upwards [actualRanges,ShortDescent.fullScoreBudget ρ (64*A) ρ0 big] with N h price
  change (64*A)*L N*(log (ShortScoreDenominator.U N ρ:ℝ)+4)≤firstLog N at price
  have a := h.firstHigh
  have b := h.nextLow
  linarith only [price,a,b]

/-- Finite ordinary numerator at the actual second cutoff, with the
original rounded score and mesh parameters. -/
theorem childNumerator (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x len h s : ℕ,
    0<x → 0<h → h≤N → log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let z := scoreCut N
    let Q := DeterminantExceptions.modulus z h
    s∣Q → log (s:ℝ)≤secondLog N →
    let y := cutoff N
    let β := SmoothRatios.saddle (secondBits N) (log (x:ℝ))
    let M := r*SmoothRatios.Ψ y x*(s:ℝ)^(-β)*SmoothSieveTransfer.signed (SmoothPatternCounts.forbidden y h Q s) β
    |((SmoothPatternCounts.numerator y x len h Q s).card:ℝ)-M|≤M*(index N x)^(-(1/10):ℝ) := by
  obtain ⟨u₀,win⟩ := eventually_atTop.1 (patternFromRH rh)
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [grows.eventually_ge_atTop (4096*(max u₀ 100)),saddleIndex,cutoffAtInput,childScoreShifts,meshRange,unitSize,geometry]
    with N big ix sieve shifts mesh unit g
  intro x len h s xp hp hn xl xh r l0 l1 z Q sq sc y β M
  let u := index N x
  let Y := secondLog N
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  have u0 : u₀≤u ∧ 100≤u := by
    change 4096*(max u₀ 100)≤slopeScale N at big
    constructor <;> linarith only [big,low,le_max_left u₀ 100,le_max_right u₀ 100]
  obtain ⟨zl,zh,order⟩ := sieve u low high
  obtain ⟨r0,r1⟩ := mesh u r low high l0 l1
  have size := unit u h low hp hn
  have zylog : log (z:ℝ)≤Y := shifts.2.2.1
  have yeq : log (y:ℝ)=Y := by
    change log ((2^secondBits N:ℕ):ℝ)=(secondBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have ypositive : 0<(y:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : (0:ℕ)<2) _)
  have rp : 0≤rate N := rpow_nonneg (zero_le_one.trans g.1) _
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr (RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num) rp)).1
  have zy : z≤y := Nat.cast_le.mp ((log_le_log_iff zp ypositive).mp (zylog.trans_eq yeq.symm))
  have qp := DeterminantExceptions.modulusPos z h
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have powZ : z^sieveOrder N≤y := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (log_le_log_iff (Nat.cast_pos.mpr (pow_pos (Nat.cast_pos.mp zp) _)) ypositive).mp
    rw [Nat.cast_pow,log_pow,yeq];exact shifts.2.1
  have up : 0<u := by linarith only [u0.2]
  have l2 : 2≤TiltedPrimeBand.L u := by
    have lg := log_le_log (by norm_num : (0:ℝ)<2^4) (by linarith only [u0.2] : (2:ℝ)^4≤8*u)
    rw [log_pow] at lg
    have half : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    change 2≤log (8*u)
    push_cast at lg
    linarith only [lg,half]
  have l5 := le_self_pow₀ (by linarith only [l2] : (1:ℝ)≤TiltedPrimeBand.L u) (by decide : 5≠0)
  have y0 := up.le.trans uy
  have money := mul_le_mul_of_nonneg_left (l2.trans l5) y0
  have sum : log ((s:ℝ)*(max (z^(sieveOrder N)) y:ℕ))≤log (y:ℝ)*(TiltedPrimeBand.L u)^5 := by
    rw [max_eq_right powZ,log_mul (Nat.cast_ne_zero.mpr sp.ne') ypositive.ne',yeq]
    linarith only [sc,money]
  have result := win u u0.1 (secondBits N) x len h Q s z (sieveOrder N) shifts.2.2.2 xp hp qp sq
    (Nat.Coprime.coprime_dvd_right sq (DeterminantExceptions.modulusCoprime z h)).symm
    (DeterminantExceptions.modulusSmooth z h) zy (by change u*log (y:ℝ)=_; rwa [yeq]) (by change u≤log (y:ℝ); rwa [yeq]) (by change log (y:ℝ)≤_; rwa [yeq])
    r0 r1 (by simpa only [y,cutoff,Nat.cast_mul] using sum) zl zh size order
  exact result

private theorem rowOne {d : ℕ} (dp : 0<d) (t : ℝ) : 1≤‖EvaluationPlane.row d t‖ := by
  let i : Fin d := ⟨0,dp⟩
  simpa only [i,EvaluationPlane.row_apply,pow_zero,abs_one] using
    EvaluationPlane.coordinateBound (EvaluationPlane.row d t) i

theorem logMeshBound : ∀ᶠ N : ℕ in atTop,0≤meshCost N ∧ meshCost N≤slopeScale N := by
  filter_upwards [ShortDescent.meshRange,geometry] with N h geo
  let a := slopeScale N
  let η := exp (-(meshCost N))
  have a1 : 1≤a := one_le_rpow geo.1 (by norm_num)
  have a0 := zero_le_one.trans a1
  have eq : ShortDescent.scale N=a := rfl
  have m := h a η (by linarith only [a0,eq]) (by linarith only [a0,eq])
    (div_le_self (exp_pos _).le (by norm_num))
    (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
  have cut : meshCost N≤TiltedLimits.eta a := by exact neg_le_neg_iff.mp (exp_le_exp.mp m.1)
  have dp : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have r0 : 0≤rate N := rpow_nonneg (zero_le_one.trans geo.1) _
  have cost0 : 0≤meshCost N := by
    have log0 := log_nonneg (by linarith only [dp] : (1:ℝ)≤100*(mainDegree N:ℝ))
    unfold ShortDescent.meshCost
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) r0) log0)
      (mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans geo.1) _)) (sq_nonneg _))
  exact ⟨cost0,cut.trans ((rpow_le_rpow_of_exponent_le a1 (by norm_num : (3/5:ℝ)≤1)).trans_eq (rpow_one a))⟩

/-- The logarithmic alphabet of every retained child radius uses the exact
original coefficient width and the smaller physical denominator strip. -/
theorem retainedEndpoint (C : ℝ) (C0 : 0≤C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b : ℕ) (t l : ℝ), 0<q → 0<h → q≤childY N →
    (childV N:ℝ)/2≤b → b≤childV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    X/(2*(cutoff N:ℝ)^C)≤l → l≤X →
    0<X ∧ h≤N ∧ log (N:ℝ)/48+2≤log l ∧
      13≤⌊l⌋₊ ∧ log (N:ℝ)/64≤log (⌊l⌋₊:ℕ) ∧ log (⌊l⌋₊:ℕ)≤4*log (N:ℝ) := by
  have lowers := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  have power := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [actualRanges,ShortScorePhysicalWidth.upperHeight,FifthSourcePairCase.actualScale,
    lowers,geometry,power.eventually_ge_atTop (4096*(C+5)),eventually_gt_atTop (0:ℕ)] with N ranges upper σshape
      degree geo huge np
  intro q h b t l qp hp qy strip bound t0 t1 hBound X lo hi
  let a := slopeScale N
  let V := (childV N:ℝ)
  let d := mainDegree N
  let p := d-1
  have d1 : 1≤d := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
  have deg : (0:ℝ)<d := Nat.cast_pos.mpr d1
  have ap : 0<a := rpow_pos_of_pos (zero_lt_one.trans_le geo.1) _
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have Wpa : a≤W N := le_mul_of_one_le_right ap.le H1
  have wp : 0<W N := ap.trans_le Wpa
  have aBig : 4096*(C+5)≤a := huge
  have Wbig : (4096:ℝ)*(C+5)≤W N := aBig.trans Wpa
  have id : a*W N=log (N:ℝ) := ShortDescent.workIdentity N (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  have npos : 0<log (N:ℝ) := by rw [←id];exact mul_pos ap wp
  have vr : 0<V := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have br : 0<(b:ℝ) := (half_pos vr).trans_le strip
  have bpos : 0<b := Nat.cast_pos.mp br
  have qpr : 0<(q:ℝ) := Nat.cast_pos.mpr qp
  have qlog : log (q:ℝ)≤W N := by
    have u := log_le_log qpr (Nat.cast_le.mpr qy)
    exact u.trans (by simpa only [childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using ranges.firstHigh)
  have py : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have ly : log (cutoff N:ℝ)≤W N := (cutoffLog N).trans_le ranges.nextHigh
  have blog : W N/32-1≤log (b:ℝ) := by
    have v := log_le_log (half_pos vr) strip
    rw [log_div vr.ne' (by norm_num)] at v
    change log (childV N:ℝ)-log 2≤_ at v
    linarith only [v,ranges.widthLow,logTwoBound]
  have nb : 0≤W N/32-1 := by linarith only [Wbig,C0]
  have pm : (79/100:ℝ)*a≤p := by
    change (4/5:ℝ)<(d:ℝ)/a at degree
    have d0 := (lt_div_iff₀ ap).mp degree
    dsimp only [p]
    rw [Nat.cast_sub d1,Nat.cast_one]
    linarith only [d0,aBig,C0]
  have mult := mul_le_mul pm blog nb (Nat.cast_nonneg p)
  have pblog : (79/3200:ℝ)*log (N:ℝ)-W N≤(p:ℝ)*log (b:ℝ) := by
    rw [←id]
    nlinarith only [mult,Wpa,ap.le]
  have R1 : (1:ℝ)≤N.size := Nat.one_le_cast.mpr (Nat.size_pos.mpr np)
  have hb : (1:ℝ)≤h := Nat.one_le_cast.mpr hp
  have f := rowOne (Nat.cast_pos.mp deg) t
  have prod : 1≤8*(N.size:ℝ)^11*(ShortScorePhysicalWidth.sigma N:ℝ)*(h:ℝ)*
      ‖EvaluationPlane.row d t‖ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (n := _) R1))
          σshape.1) hb) f
  have Xlower : (b:ℝ)^p/q≤X := by
    apply div_le_div_of_nonneg_right _ qpr.le
    change (b:ℝ)^p≤8*↑N.size^11*↑(ShortScorePhysicalWidth.sigma N)*↑h*(b:ℝ)^p*‖EvaluationPlane.row d t‖
    exact (le_mul_of_one_le_right (pow_nonneg br.le _) prod).trans_eq (by ring)
  have Xp : 0<X := (div_pos (pow_pos br _) qpr).trans_le Xlower
  have Xlog := log_le_log (div_pos (pow_pos br _) qpr) Xlower
  rw [log_div (pow_pos br p).ne' qpr.ne',log_pow] at Xlog
  have ll : 0<l := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos py _))).trans_le lo
  have llog := log_le_log (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos py _))) lo
  rw [log_div Xp.ne' (mul_pos (by norm_num) (rpow_pos_of_pos py _)).ne',
    log_mul (by norm_num) (rpow_pos_of_pos py _).ne',log_rpow py] at llog
  have trim := mul_le_mul_of_nonneg_left ly C0
  have big : (C+4)*W N≤log (N:ℝ)/4096 := by
    have w := mul_le_mul_of_nonneg_right aBig wp.le
    rw [←id]
    nlinarith only [w,wp.le]
  have lower : log (N:ℝ)/48+2≤log l := by
    linarith only [pblog,qlog,Xlog,llog,trim,logTwoBound,big,Wbig,C0,npos.le]
  have l2 : 2≤l := (log_le_log_iff (by norm_num) ll).mp (by linarith only [lower,npos.le,logTwoBound])
  let x := ⌊l⌋₊
  have xHalf : l/2≤(x:ℝ) := by have g := Nat.lt_floor_add_one l;change l<(x:ℝ)+1 at g;linarith only [g,l2]
  have xp : 0<(x:ℝ) := (half_pos ll).trans_le xHalf
  have xlo := log_le_log (half_pos ll) xHalf
  rw [log_div ll.ne' (by norm_num)] at xlo
  have floorLo : log (N:ℝ)/64≤log (x:ℝ) := by linarith only [lower,xlo,npos.le,logTwoBound]
  have x13 : (13:ℝ)≤x := (log_le_log_iff (by norm_num) xp).mp (by
    have z := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<13)
    have dW := mul_le_mul_of_nonneg_right aBig wp.le
    rw [id] at dW
    nlinarith only [floorLo,z,dW,C0,wp.le,Wbig])
  have parent : b≤parentV N := bound.trans ranges.widthHigh
  have Hparent := hBound.trans (Nat.mul_le_mul_left _ ranges.widthHigh)
  obtain ⟨hn,hx⟩ := upper q h b t qp hp bpos parent t0 t1 (ShortScorePhysicalWidth.fieldStrip N h Hparent)
  have floorHi : log (x:ℝ)≤4*log (N:ℝ) := (log_le_log xp ((Nat.floor_le ll.le).trans hi)).trans hx
  exact ⟨Xp,hn,lower,by exact_mod_cast x13,floorLo,floorHi⟩

open ShortDescent (retainedSmall)

theorem childConditional (rh : RiemannHypothesis) (ρ c : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) :
    ∀ᶠ N : ℕ in atTop,∀ x len h s : ℕ,0<x → 0<h → h≤N →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let Q := DeterminantExceptions.modulus (scoreCut N) h
    s∣Q → s≤ShortScoreDenominator.U N ρ →
    let y := cutoff N
    let β := SmoothRatios.saddle (secondBits N) (log (x:ℝ))
    let M := SaddleFormula.shape (SmoothRatios.Ψ y x/x) β h y Q s
    let p := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd Q) (ScalarPopulations.ordinary y) s
    |p-M|≤2*((index N x)^(-(1/10):ℝ)+3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16)*M := by
  filter_upwards [childNumerator rh,ShortScoreDenominator.unitCell ρ c ρ0 cp,childFullScoreBudget ρ 1 ρ0 le_rfl,geometry,saddleIndex,Ltop.eventually_ge_atTop 1]
    with N num den cut g ix ll
  intro x len h s xp hp hn xl xh width r l0 l1 Q sq small y β M p
  let A : ℝ := (SmoothPatternCounts.numerator y x len h Q s).card
  let C : ℝ := ((ContentProjection.cell x len h).filter (fun n => n.gcd Q=s)).card
  let mass := ((h.totient:ℝ)*len/h)*UnitCellPattern.probability Q s
  let η := 3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16
  let ε := (index N x)^(-(1/10):ℝ)
  have dp := zero_lt_one.trans_le g.1
  have rr : 0<r := (div_pos (exp_pos _) (by norm_num : (0:ℝ)<4)).trans_le l0
  have lp : 0<len := by
    by_contra! bad
    have zero : len=0 := by omega
    simp [r,zero] at rr
  have qp := DeterminantExceptions.modulusPos (scoreCut N) h
  have sp := Nat.pos_of_dvd_of_pos sq qp
  have d : |C-mass|≤mass*η := den x len h s hp lp width sq small
  have lu := log_natCast_nonneg (ShortScoreDenominator.U N ρ)
  have sc := log_le_log (Nat.cast_pos.mpr sp : 0<(s:ℝ)) (Nat.cast_le.mpr small)
  have cash := mul_le_mul_of_nonneg_right ll (show 0≤log (ShortScoreDenominator.U N ρ:ℝ)+4 by linarith only [lu])
  have shift : log (s:ℝ)≤secondLog N := by linarith only [cut,cash,sc]
  have unity := num x len h s xp hp hn xl xh l0 l1 sq shift
  have iden : r*SmoothRatios.Ψ y x*(s:ℝ)^(-β)*SmoothSieveTransfer.signed (SmoothPatternCounts.forbidden y h Q s) β=mass*M := by
    rw [←SaddleFormula.factorShape _ _ h y Q s len hp qp sq (DeterminantExceptions.modulusCoprime _ _)]
    dsimp only [r]
    ring
  change |A-_|≤_*ε at unity
  rw [iden] at unity
  have ep : 0<ε := by
    have a : 0<slopeScale N := rpow_pos_of_pos dp _
    have b := (ix x xl xh).1
    exact rpow_pos_of_pos (pos_of_mul_pos_right (a.trans_le b) (by norm_num : (0:ℝ)≤4096)) _
  have hs : 0<(s:ℝ) := Nat.cast_pos.mpr sp
  have dens := PatternFrequency.densityPositive (Q/s).primeFactors fun _ hx => Nat.prime_of_mem_primeFactors hx
  have mp : 0<mass := mul_pos
    (div_pos (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)) (Nat.cast_pos.mpr lp)) (Nat.cast_pos.mpr hp))
    (mul_pos (div_pos zero_lt_one hs) dens)
  have mz : 0≤M := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans unity) ep) mp
  have h0 := mul_nonneg (rpow_nonneg dp.le (1/3:ℝ)) (zero_le_one.trans g.2.1)
  have k0 : 0≤ShortScoreDenominator.κ N ρ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ρ0) h0)
    (mul_nonneg (by norm_num) (rpow_nonneg dp.le _))
  have eh : exp (-(ShortScoreDenominator.κ N ρ+H N))≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg k0 h0))
  have ez : 0≤η := by dsimp [η];positivity
  have half : η≤1/2 := by dsimp only [η];linarith only [eh]
  rw [show p=A/C from SaddleFormula.conditionalMean y x len h Q s]
  exact SaddleFormula.quotientError A C mass M ε η mp mz ep.le ez half unity d


theorem childRetainedTilt (ρ b : ℝ) (ρ0 : 0≤ρ) (bp : 0<b) (b1 : b≤1) : ∀ᶠ N : ℕ in atTop,
    ∀x s : ℕ,log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) → 0<s → s≤ShortScoreDenominator.U N ρ →
    let β := SmoothRatios.saddle (secondBits N) (log (x:ℝ))
    3/4≤β ∧ β≤1 ∧ 1/(index N x)≤b ∧
      (1-β)*(log (s:ℝ)+log (scoreCut N:ℝ)+4)≤b := by
  obtain ⟨u₀,pars⟩ := eventually_atTop.mp TiltedPhysicalBand.parameters
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  have short' := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  have A1 : 1≤64/b := (le_div_iff₀ bp).mpr (by linarith only [b1])
  filter_upwards [saddleIndex,childScoreShifts,childFullScoreBudget ρ (64/b) ρ0 A1,geometry,
    grows.eventually_ge_atTop (4096*max u₀ (2/b)),short'] with N ix shifts price g huge room
  intro x s xl xh sp kept β
  let u := index N x
  let Y := secondLog N
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  change 4096*max u₀ (2/b)≤slopeScale N at huge
  have b2 := le_max_right u₀ (2/b)
  have u0 : u₀≤u := by linarith only [huge,low,le_max_left u₀ (2/b)]
  obtain ⟨ul,_l1,slow⟩ := pars u u0
  have up : 0<u := by linarith only [ul]
  have yp : 0<Y := up.trans_le uy
  have bu : 1/u≤b := (div_le_iff₀ up).mpr (by
    have a : 2/b≤u := by linarith only [huge,low,b2]
    have m := (div_le_iff₀ bp).mp a
    linarith only [m,mul_comm u b])
  have ylog : log (((2^secondBits N:ℕ):ℝ))=Y := by
    change log (((2^secondBits N:ℕ):ℝ))=(secondBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have data := TiltedPhysicalPrefix.saddleAt (secondBits N) shifts.2.2.2 ul slow (ylog ▸ uy)
  change 3/4≤SmoothRatios.saddle _ (u*log (((2^secondBits N:ℕ):ℝ))) ∧ _ at data
  rw [ylog,eq] at data
  obtain ⟨bb,bo,field⟩ := data
  change 3/4≤β at bb
  change β≤1 at bo
  have sadd : DyadicSaddle.pressure (2^secondBits N) β=u*log (((2^secondBits N:ℕ):ℝ)) := by rw [ylog,eq];exact field
  have lim := (DyadicSaddle.steep (secondBits N) shifts.2.2.2 u β ul (by linarith only [bb]) bo sadd).1
  rw [ylog] at lim
  rw [rpow_one] at room
  change 4096*slopeScale N≤D N at room
  change u≤256*slopeScale N at high
  have sell : log (8*u)≤L N := log_le_log (mul_pos (by norm_num) up) (by change 8*u≤2*D N;linarith only [high,room,up])
  have Ytilt : (1-β)*Y≤32*L N := lim.trans (mul_le_mul_of_nonneg_left sell (by norm_num))
  let U := ShortScoreDenominator.U N ρ
  let z := scoreCut N
  have dp := zero_lt_one.trans_le g.1
  have rr : 1≤rate N := one_le_rpow g.1 (by norm_num)
  have rr0 := zero_le_one.trans rr
  have hr : 1≤H N := (one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3)).trans
    (le_mul_of_one_le_right (rpow_nonneg dp.le _) g.2.1)
  have zn := RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) rr0)
  have zp : 0<(z:ℝ) := Nat.cast_pos.mpr zn.1
  have zlog := log_natCast_nonneg z
  have zz : log (z:ℝ)≤log (2*(z:ℝ)) := log_le_log zp (by linarith only [zp])
  have mult : 1≤(4*ρ+100)*(H N+rate N) := by nlinarith only [mul_nonneg ρ0 (add_nonneg (zero_le_one.trans hr) rr0),hr,rr]
  have upper : log (z:ℝ)≤ShortScoreDenominator.logU N ρ := zz.trans (le_mul_of_one_le_left (zlog.trans zz) mult)
  have zU := upper.trans (RoundedScoreCutoffs.ceilLog (zlog.trans upper)).2.1
  change log (z:ℝ)≤log (U:ℝ) at zU
  have sU : log (s:ℝ)≤log (U:ℝ) := log_le_log (Nat.cast_pos.mpr sp : 0<(s:ℝ)) (Nat.cast_le.mpr kept)
  let J := log (s:ℝ)+log (z:ℝ)+4
  have jr : J≤2*(log (U:ℝ)+4) := by dsimp only [J];linarith only [sU,zU]
  have jz : 0≤J := by dsimp only [J];linarith only [zlog,log_natCast_nonneg s]
  have rly := mul_le_mul_of_nonneg_right Ytilt jz
  have L0 : 0≤L N := log_nonneg (by change (1:ℝ)≤2*D N;linarith only [g.1])
  have hj := mul_le_mul_of_nonneg_left jr (mul_nonneg (by norm_num : (0:ℝ)≤32) L0)
  have cash := mul_le_mul_of_nonneg_right price bp.le
  change 64/b*L N*(log (U:ℝ)+4)*b≤Y*b at cash
  rw [show 64/b*L N*(log (U:ℝ)+4)*b=64*L N*(log (U:ℝ)+4) by field_simp] at cash
  refine ⟨bb,bo,bu,(le_of_mul_le_mul_right ?_ yp)⟩
  change (1-β)*J*Y≤b*Y
  nlinarith only [cash,rly,hj]

/-- Uniform ordinary success density, including the rare but retained scores
up to the actual upper clipping threshold at the fifth source. -/

theorem childAllScores (rh : RiemannHypothesis) (ρ c ε : ℝ) (ρ0 : 0≤ρ) (cp : 0<c) (ep : 0<ε) :
    ∀ᶠ N : ℕ in atTop,∀ x len h s : ℕ,0<x → 0<h → h≤N →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let Q := DeterminantExceptions.modulus (scoreCut N) h
    s∣Q → s≤ShortScoreDenominator.U N ρ →
    let y := cutoff N
    let d := SmoothRatios.Ψ y x/x
    let p := ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd Q) (ScalarPopulations.ordinary y) s
    |p/d-1|≤ε := by
  let b := min (1/16:ℝ) (ε/20)
  have bp : 0<b := lt_min (by norm_num) (div_pos ep (by norm_num))
  have bs : b≤1/16 := min_le_left _ _
  have target : 20*b≤ε := by have m : b≤ε/20 := min_le_right _ _;linarith only [m]
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  obtain ⟨u₀,powSmall⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).eventually (gt_mem_nhds bp))
  filter_upwards [childConditional rh ρ c ρ0 cp,childRetainedTilt ρ b ρ0 bp (by linarith only [bs]),saddleIndex,
    cutoffAtInput,childScoreShifts,unitSize,geometry,grows.eventually_ge_atTop (4096*u₀),
    ShortScoreDenominator.vanishingReserve.eventually (gt_mem_nhds bp)]
    with N prob tilt ix sieve shifts units g big mesh
  intro x len h s xp hp hn xl xh width r l0 l1 Q sq kept y d p
  let β := SmoothRatios.saddle (secondBits N) (log (x:ℝ))
  let M := SaddleFormula.shape d β h y Q s
  let z := scoreCut N
  let u := index N x
  have positive : 0<d := div_pos (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  obtain ⟨low,_,_,_⟩ := ix x xl xh
  have high := (ix x xl xh).2.1
  have cut := sieve u low high
  have qp := DeterminantExceptions.modulusPos z h
  obtain ⟨bb,bo,ub,tilted⟩ := tilt x s xl xh (Nat.pos_of_dvd_of_pos sq qp) kept
  have up : 0<u := pos_of_mul_pos_right ((rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)).trans_le low) (by norm_num : (0:ℝ)≤4096)
  have one : 1≤u := by by_contra! hu;have a := (div_le_iff₀ up).mp ub; nlinarith only [a,bs,up,hu,mul_le_mul_of_nonneg_right bs up.le]
  have z1 : 1≤(z:ℝ) := (one_le_pow₀ (n := 10) one).trans cut.1
  have zp : 0<z := Nat.cast_pos.mp (zero_lt_one.trans_le z1)
  have yp : 0<(y:ℝ) := Nat.cast_pos.mpr (pow_pos (by decide : (0:ℕ)<2) _)
  have yl : log (y:ℝ)=secondLog N := by
    change log (((2^secondBits N:ℕ):ℝ))=(secondBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have zy := (Nat.cast_le (α:=ℝ)).mp ((log_le_log_iff (Nat.cast_pos.mpr zp) yp).mp (shifts.2.2.1.trans_eq yl.symm))
  have shape : |M/d-1|≤12*b := ShortDescent.unitScoreShape hp zp zy qp (DeterminantExceptions.modulusSmooth z h) sq
    positive bb bo one cut.1 (units u h low hp hn) ub bs tilted
  have law := prob x len h s xp hp hn xl xh width l0 l1 sq kept
  change |p-M|≤2*(u^(-(1/10):ℝ)+3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16)*M at law
  change 4096*u₀≤slopeScale N at big
  have err : u^(-(1/10):ℝ)≤b := (powSmall u (by linarith only [big,low])).le
  have dp := zero_lt_one.trans_le g.1
  have hn0 : 0≤H N := mul_nonneg (rpow_nonneg dp.le _) (zero_le_one.trans g.2.1)
  have κ0 : 0≤ShortScoreDenominator.κ N ρ := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) ρ0) hn0)
    (mul_nonneg (by norm_num) (rpow_nonneg dp.le _))
  have eta := exp_le_exp.mpr (show -(ShortScoreDenominator.κ N ρ+H N)≤ -H N by linarith only [κ0])
  change exp (-H N)<b at mesh
  have charge : 2*(u^(-(1/10):ℝ)+3*exp (-(ShortScoreDenominator.κ N ρ+H N))/16)≤4*b := by linarith only [err,eta,mesh,bp]
  have MM := abs_le.mp shape
  have mz : 0≤M := by simpa only [zero_mul] using (le_div_iff₀ positive).mp (by linarith only [MM.1,bs] : 0≤M/d)
  have mm : M/d≤2 := by linarith only [MM.2,bs]
  have price : |p-M|/d≤8*b := by
    apply (div_le_div_of_nonneg_right (law.trans (mul_le_mul_of_nonneg_right charge mz)) positive.le).trans
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left mm (show 0≤4*b by linarith only [bp])]
  have add := abs_add_le ((p-M)/d) (M/d-1)
  rw [show (p-M)/d+(M/d-1)=p/d-1 by ring,abs_div,abs_of_pos positive] at add
  linarith only [add,price,shape,target]

theorem childDeterminantSize : ∀ᶠ N : ℕ in atTop,∀K : ℕ,0<K → K≤2*(childV N)^2 →
    log (K:ℝ)≤22*secondLog N ∧ K≤N := by
  filter_upwards [actualRanges,FifthChildRationalPopulation.childExponent,ShortDescent.determinantSize]
    with N ranges width parent
  intro K kp diam
  have bound := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ranges.widthHigh 2)
  have parentN := (parent K kp (diam.trans bound)).2
  have logV : 0<(childV N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have fit := log_le_log (Nat.cast_pos.mpr kp : (0:ℝ)<K) (Nat.cast_le.mpr diam)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,log_mul (by norm_num) (pow_ne_zero _ logV.ne'),log_pow] at fit
  have upper : log (childV N:ℝ)≤(3/5:ℝ)*firstLog N := by
    simpa only [FifthChildRationalPopulation.Width,childY,firstLog,Nat.cast_pow,Nat.cast_ofNat,log_pow] using width.2.2.2
  have b64 : (64:ℝ)≤secondBits N := Nat.cast_le.mpr ranges.bits
  have l2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  have sec : 1≤secondLog N := by
    have r := mul_le_mul b64 l2 (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg (secondBits N))
    change (64:ℝ)*(1/2)≤secondLog N at r
    linarith only [r]
  exact ⟨by push_cast at fit;linarith only [fit,upper,ranges.nextRatio,logTwoBound,sec],parentN⟩

set_option maxRecDepth 12000 in
theorem childFullContent (rh : RiemannHypothesis) : ∀ᶠ N : ℕ in atTop,∀x len h K : ℕ,
    0<x → 0<h → h≤N → 0<K → K≤2*(childV N)^2 → h.Coprime K → 2*(h*K)≤len →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let y := cutoff N
    let u := index N x
    ∀t, ContentProjection.mean (ContentProjection.cell x len h) (fun n => n.gcd K) (ScalarPopulations.ordinary y) t
       ≤4*u^8*(8*u)^704*(SmoothRatios.Ψ y x/x) := by
  obtain ⟨u₀,all⟩ := eventually_atTop.mp (((PhysicalSmoothSieve.segmentFrom rh).and TiltedPhysicalBand.parameters).and
    (TiltedLimits.polylog PhysicalSmoothWindow.constant 12 (by norm_num : (0:ℝ)<1)))
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [saddleIndex,childScoreShifts,meshRange,unitSize,childDeterminantSize,grows.eventually_ge_atTop (4096*u₀)]
    with N ix shifts mesh units det large
  intro x len h K xp hp hn kp size cop wide xl xh r rl rr y u t
  obtain ⟨low,high,uy,yu,eq⟩ := ix x xl xh
  obtain ⟨kl,kh⟩ := det K kp size
  have unitH := units u h low hp hn
  have unitK := units u K low kp kh
  change 4096*u₀≤slopeScale N at large
  obtain ⟨⟨counted,par⟩,scalar⟩ := all u (by linarith only [large,low])
  obtain ⟨ul,_,slow⟩ := par
  have up : 0<u := by linarith only [ul]
  have lG : 2≤TiltedPrimeBand.L u := by
    have b := log_le_log (by norm_num : (0:ℝ)<2^4) (by linarith only [ul] : (2:ℝ)^4≤8*u)
    rw [log_pow] at b
    change 2≤log (8*u)
    push_cast at b
    have half : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
    linarith only [b,half]
  have yl : log (y:ℝ)=secondLog N := by
    change log (((2^secondBits N:ℕ):ℝ))=(secondBits N:ℝ)*log 2
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow]
  let β := SmoothRatios.saddle (secondBits N) (log (x:ℝ))
  have frame := TiltedPhysicalPrefix.saddleAt (secondBits N) shifts.2.2.2 ul slow (yl ▸ uy)
  have realY : log (((2^secondBits N:ℕ):ℝ))=secondLog N := yl
  change 3/4≤SmoothRatios.saddle _ (u*log (((2^secondBits N:ℕ):ℝ))) ∧ _ at frame
  rw [realY,eq] at frame
  obtain ⟨bb,bo,pressure⟩ := frame
  change β≤1 at bo
  have y0 := up.le.trans uy
  have d := DyadicSaddle.steep (secondBits N) shifts.2.2.2 u β ul (by linarith only [bb]) bo
    (by change DyadicSaddle.pressure y β=u*log (y:ℝ);rw [yl,eq];exact pressure)
  have steep : (1-β)*secondLog N≤32*log (8*u) := by have a := d.1;change (1-β)*log (y:ℝ)≤_ at a;rwa [yl] at a
  have gpow := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) lG 5
  have pay : 22*secondLog N≤secondLog N*(TiltedPrimeBand.L u)^5 :=
    (mul_comm (22:ℝ) _).le.trans (mul_le_mul_of_nonneg_left (by linarith only [gpow] : 22≤(TiltedPrimeBand.L u)^5) y0)
  let ρ := SmoothRatios.Ψ y x/(x:ℝ)
  have rp : 0<ρ := div_pos (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  let peak := (8*u)^704
  have pz : 0≤peak := pow_nonneg (by linarith only [up]) _
  have iz := (mesh u r low high rl rr)
  rw [rpow_one] at scalar
  have precision : PhysicalSmoothWindow.precision u≤1 := (div_le_one up).mpr scalar
  have law := ScalarContentBounds.ordinaryContent x len h K y (2*peak) ρ
    (mul_nonneg (mul_nonneg (by norm_num) pz) rp.le) hp kp cop wide (fun a ha => ?_) t
  · have loss := mul_le_mul unitH unitK (Nat.cast_nonneg K.size) (pow_nonneg up.le 4)
    change (h.size:ℝ)*K.size≤u^4*u^4 at loss
    have c : ScalarPopulations.loss h K≤2*u^8 := by unfold ScalarPopulations.loss;nlinarith only [loss]
    exact law.trans ((mul_le_mul_of_nonneg_right c (by positivity : 0≤2*peak*ρ)).trans_eq (by dsimp only [peak,ρ];ring))
  · have ap := Nat.pos_of_dvd_of_pos ha kp
    have ar : 0<(a:ℝ) := Nat.cast_pos.mpr ap
    have sizeA := log_le_log ar (Nat.cast_le.mpr (Nat.le_of_dvd kp ha))
    have la := sizeA.trans kl
    have sc := counted (secondBits N) x len a shifts.2.2.2 xp ap
      (by change u*log (y:ℝ)=_;rwa [yl]) (by change u≤log (y:ℝ);rwa [yl]) (by change log (y:ℝ)≤_;rwa [yl])
      iz.1 iz.2 (by change log (a:ℝ)≤log (y:ℝ)*_;rw [yl];exact la.trans pay)
    let m := r*SmoothRatios.Ψ y x*(a:ℝ)^(-β)
    change |_ -m|≤m*PhysicalSmoothWindow.precision u at sc
    have posR := (div_pos (exp_pos _) (by norm_num : (0:ℝ)<4)).trans_le rl
    have mz : 0≤m := mul_nonneg (mul_nonneg posR.le (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)).le) (rpow_nonneg ar.le _)
    have ceiling := (le_abs_self _).trans (sc.trans (mul_le_of_le_one_right mz precision))
    have tf := mul_le_mul_of_nonneg_left la (sub_nonneg.mpr bo)
    have le : (1-β)*log (a:ℝ)≤704*log (8*u) := by nlinarith only [steep,tf]
    have power : (a:ℝ)^(1-β)≤peak := by
      rw [rpow_def_of_pos ar]
      change _≤(8*u)^704
      rw [←exp_log (pow_pos (mul_pos (by norm_num : (0:ℝ)<8) up) 704),exp_le_exp,log_pow]
      push_cast;linarith only [le,mul_comm (log (a:ℝ)) (1-β)]
    have id : m=((len:ℝ)/a)*ρ*((a:ℝ)^(1-β)) := by
      rw [sub_eq_add_neg,rpow_add ar,rpow_one]
      dsimp only [m,r,ρ]
      field_simp [ar.ne'] <;> ring
    have base := mul_le_mul_of_nonneg_left power (mul_nonneg (div_nonneg (Nat.cast_nonneg len) ar.le) rp.le)
    rw [←id] at base
    change ((ScalarPopulations.segment y x len a).card:ℝ)-m≤m at ceiling
    nlinarith only [ceiling,base]

def childContentEnergy (N x len h K : ℕ) : ℝ :=
  let y := cutoff N
  let Q := DeterminantExceptions.modulus (scoreCut N) h
  let d := SmoothRatios.Ψ y x/x
  let U := ShortScoreDenominator.U N 2048
  let rem := fun n => ScalarPopulations.ordinary y n-
    PhysicalSignedPhase.proxy (.ordinary : PhysicalSignedPhase.Test y) x len h (scoreCut N) U d (n.gcd Q)
  (∑t∈K.divisors,((K/t).totient:ℝ)*(ContentProjection.mean (ContentProjection.cell x len h)
     (fun n => n.gcd K) rem t)^2)/(K:ℝ)

/-- Exponential determinant energy on one physical fifth-source scalar
cell. The ordinary indicator, original cell, saturated score, clipped
proxy, unseen determinant primes and every determinant content are explicit. -/
theorem childEnergy (rh : RiemannHypothesis) (c : ℝ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,∀x len h K : ℕ,
    0<x → 0<h → h≤N → 0<K → K≤2*(childV N)^2 → h.Coprime K → 2*(h*K)≤len →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    let u := index N x
    let dens := SmoothRatios.Ψ (cutoff N) x/x
    childContentEnergy N x len h K ≤ (128*u^4*(4*u^8*(8*u)^704+2)^2+16)*dens^2*exp (-(80*rate N)) := by
  filter_upwards [childAllScores rh 2048 c 1 (by norm_num) cp (by norm_num),childFullContent rh,
    densityFloor rh,FifthScoreTail.actual 2048 c (by norm_num) cp,
    ShortScoreDenominator.prices 2048 c (by norm_num) cp,geometry,saddleIndex,unitSize,childDeterminantSize]
    with N success full density tails priced g ix units det
  intro x len h K xp hp hn kp size cop wide xl xh width r rl rr u dens
  let y := cutoff N
  let z := scoreCut N
  let Q := DeterminantExceptions.modulus z h
  let U := ShortScoreDenominator.U N 2048
  let τ := ScaleUnitSieve.tau z
  let S := fun n : ℕ => n.gcd Q
  let F := ScalarPopulations.ordinary y
  let cell := ContentProjection.cell x len h
  let d := ContentProjection.mean cell S (fun n => if S n≤U then F n else 0)
  let M := 4*u^8*(8*u)^704*dens
  have dp := zero_lt_one.trans_le g.1
  have rp : 0<dens := div_pos (SmoothRatios.positive (show 1≤(x:ℝ) by exact_mod_cast xp)) (Nat.cast_pos.mpr xp)
  have mp : 0≤M := by dsimp only [M];positivity
  have lp : 0<len := (Nat.mul_pos (by decide : 0<2) (Nat.mul_pos hp kp)).trans_le wide
  have zpos : 0<z := (RoundedScoreCutoffs.ceilLog (mul_nonneg (by norm_num : (0:ℝ)≤1000) (rpow_nonneg dp.le (13/100:ℝ)))).1
  have Ur : exp (ShortScoreDenominator.logU N 2048)≤(U:ℝ) := Nat.le_ceil _
  have Up : 0<U := Nat.cast_pos.mp ((exp_pos _).trans_le Ur)
  have pe := priced h len hp lp width
  obtain ⟨inv,thin,tail⟩ := tails h len hp lp width
  have mean := full x len h K xp hp hn kp size cop wide xl xh rl rr
  have d0 (n : ℕ) : d (S n)=if S n≤U then ContentProjection.mean cell S F (S n) else 0 :=
    SaddleFormula.retained x len h Q U (S n) F
  have cap (n : ℕ) : d (S n)≤2*dens := by
    rw [d0]
    split
    · rename_i keep
      have a := success x len h (S n) xp hp hn xl xh width rl rr (Nat.gcd_dvd_right n Q) keep
      have b := (abs_le.mp a).2
      change ContentProjection.mean cell S F (S n)/dens-1≤1 at b
      apply (div_le_iff₀ rp).mp
      linarith only [b]
    · linarith only [rp]
  have indicator (n : ℕ) : 0≤F n ∧ F n≤1 := by
    dsimp only [F,ScalarPopulations.ordinary];split <;> norm_num
  have en := DeterminantTransfer.periodEnergy x len h K z U U F M dens 2 τ 1 hp kp zpos Up Up cop wide
    pe.1 pe.2.1 pe.2.2.1 rp.le mp (fun n _ => indicator n) mean (fun n _ _ => cap n) (fun n _ => cap n)
  have H1 : 1≤H N := (one_le_rpow g.1 (by norm_num : (0:ℝ)≤1/3)).trans (le_mul_of_one_le_right (rpow_nonneg dp.le _) g.2.1)
  have two := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have cut : DeterminantTransfer.tail U z h len τ 1≤exp (-(80*rate N+2*log 2)) := tail.trans
    (exp_le_exp.mpr (by change -(2*2048*H N+80*rate N)≤_;linarith only [H1,two]))
  have largeTail : DeterminantTransfer.tail U z h len τ 1≤exp (-(80*rate N+2*(2048*H N))) := by
    apply tail.trans_eq
    congr 1
    change -(2*2048*H N+80*rate N)= -(80*rate N+2*(2048*H N))
    ring
  have bound := PhysicalDeterminantPrices.energy (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg K.primeFactors.card)
    (exp_log (by norm_num : (0:ℝ)<2)).symm.le (density x xp xl xh) inv thin cut largeTail en
  have eq (n : ℕ) : min (d (S n)) (2*dens)=PhysicalSignedPhase.proxy (.ordinary : PhysicalSignedPhase.Test y)
      x len h z U dens (S n) := by rw [d0];rfl
  change (∑t∈K.divisors,((K/t).totient:ℝ)*(ContentProjection.mean cell (fun n => n.gcd K)
    (fun n => F n-min (d (S n)) (2*dens)) t)^2)/(K:ℝ)≤_ at bound
  simp_rw [eq] at bound
  have kh := (det K kp size).2
  have num : (K.primeFactors.card:ℝ)≤u^4 := (Nat.cast_le.mpr (TotientLoss.primeCount K kp).le).trans
    (units u K (ix x xl xh).1 kp kh)
  have adjust := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left num (by norm_num : (0:ℝ)≤128)) (sq_nonneg (M+2*dens))
  have priced' := mul_le_mul_of_nonneg_right (add_le_add_left adjust (16*dens^2)) (exp_pos (-(80*rate N))).le
  apply bound.trans
  change _≤(128*u^4*(4*u^8*(8*u)^704+2)^2+16)*dens^2*exp (-(80*rate N))
  convert priced' using 1; dsimp only [M,ShortScoreDenominator.R,rate]; ring

set_option maxRecDepth 12000 in
theorem childEnergyRate (rh : RiemannHypothesis) (c : ℝ) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,∀x len h K : ℕ,
    0<x → 0<h → h≤N → 0<K → K≤2*(childV N)^2 → h.Coprime K → 2*(h*K)≤len →
    log (N:ℝ)/64≤log (x:ℝ) → log (x:ℝ)≤4*log (N:ℝ) →
    c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) →
    let r := (len:ℝ)/(x:ℝ)
    exp (-(meshCost N))/4≤r → r≤2*exp (-(meshCost N)) →
    childContentEnergy N x len h K≤(SmoothRatios.Ψ (cutoff N) x/x)^2*exp (-(79*rate N)) := by
  have sep := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [childEnergy rh c cp,ShortDescent.absorbEnergy,saddleIndex,geometry,sep] with N energy absorb ix g bound
  intro x len h K xp hp hn kp size cop wide xl xh width r rl rr
  let u := index N x
  obtain ⟨low,high,_⟩ := ix x xl xh
  change u≤256*slopeScale N at high
  have uz : 0≤u := (pos_of_mul_pos_right ((rpow_pos_of_pos (zero_lt_one.trans_le g.1) (1/3:ℝ)).trans_le low) (by norm_num : (0:ℝ)≤4096)).le
  rw [rpow_one] at bound
  change 4096*slopeScale N≤D N at bound
  have a := absorb u uz (by linarith only [bound,high,uz])
  have price := mul_le_mul_of_nonneg_left a (sq_nonneg (SmoothRatios.Ψ (cutoff N) x/x))
  exact (energy x len h K xp hp hn kp size cop wide xl xh width rl rr).trans
    ((by ac_rfl : (128*u^4*(4*u^8*(8*u)^704+2)^2+16)*(SmoothRatios.Ψ (cutoff N) x/x)^2*exp (-(80*rate N))=
      (SmoothRatios.Ψ (cutoff N) x/x)^2*((128*u^4*(4*u^8*(8*u)^704+2)^2+16)*exp (-(80*rate N)))).le.trans price)

theorem workEqDenominator (N : ℕ) (dp : 0<D N) : W N=ShortScoreDenominator.W N := by
  change (D N)^(1/3:ℝ)*((D N)^(1/3:ℝ)*lam N)=(D N)^(2/3:ℝ)*lam N
  rw [←mul_assoc,←rpow_add dp];norm_num

/-- Rounding the actual child cell leaves both the height and full
height-determinant progressions in the short-interval range. -/
theorem retainedCell (C c : ℝ) (C0 : 0≤C) (cp : 0<c) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t l r : ℝ), 0<q → 0<h → 0<k → q≤childY N →
    (childV N:ℝ)/2≤b → b≤childV N →
    0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N → q*k≤2*(childV N)^2 →
    let X := ShortScorePhysicalWidth.outer N q h b t
    X/(2*(cutoff N:ℝ)^C)≤l → l≤X →
    let η := exp (-(meshCost N))
    η/3≤r → r≤η →
    let x := ⌊l⌋₊
    let len := ShortScorePhysicalWidth.integerLength l r
    0<x ∧ 0<len ∧ h≤N ∧ log (N:ℝ)/64≤log (x:ℝ) ∧ log (x:ℝ)≤4*log (N:ℝ) ∧
      η/4≤(len:ℝ)/x ∧ (len:ℝ)/x≤2*η ∧
      ((h*k:ℕ):ℝ)≤(x:ℝ)^(1/8:ℝ) ∧ (x:ℝ)^(15/16:ℝ)≤len ∧ len≤x ∧ 2*(h*k)≤len ∧
      c*ShortScoreDenominator.W N≤log ((len:ℝ)/((h*k:ℕ):ℝ)) ∧
      c*ShortScoreDenominator.W N≤log ((len:ℝ)/h) := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [actualRanges,retainedEndpoint C C0,logMeshBound,geometry,ShortScorePhysicalWidth.phaseSizes,
    grow.eventually_ge_atTop (256*(c+5))] with N ranges endpoints mesh geo phase big
  intro q h b k t l r qp hp kp qY bL bU tL tU hB det X lo hi η rL rU x len
  obtain ⟨Xp,hn,lL,_,xL,xU⟩ := endpoints q h b t l qp hp qY bL bU tL tU hB lo hi
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have lp : 0<l := (div_pos Xp (mul_pos (by norm_num) (rpow_pos_of_pos yp C))).trans_le lo
  have ep : 0<η := exp_pos _
  have e1 : η≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr mesh.1)
  have rp : 0<r := (div_pos ep (by norm_num)).trans_le rL
  have rlog := log_le_log (div_pos ep (by norm_num)) rL
  change log (exp (-(meshCost N))/3)≤log r at rlog
  rw [log_div (exp_ne_zero _) (by norm_num),log_exp] at rlog
  have W1 : 1≤W N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num))
    (one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1)
  have a1 : 1≤slopeScale N := one_le_rpow geo.1 (by norm_num)
  have Wlow : 256*(c+5)≤W N := big.trans (le_mul_of_one_le_right (zero_le_one.trans a1)
    (one_le_mul_of_one_le_of_one_le a1 geo.2.1))

  have id : slopeScale N*W N=log (N:ℝ) := ShortDescent.workIdentity N
    (zero_lt_one.trans_le geo.1) (zero_lt_one.trans_le geo.2.1)
  have long : (4:ℝ)≤r*l := (log_le_log_iff (by norm_num) (mul_pos rp lp)).mp (by
    rw [log_mul rp.ne' lp.ne']
    have a := mul_le_mul_of_nonneg_left Wlow (zero_le_one.trans a1)
    rw [id] at a
    have ca := mul_nonneg cp.le (zero_le_one.trans a1)
    nlinarith only [lL,rlog,mesh.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),a,a1,ca])
  obtain ⟨xp,wL,wU⟩ := ShortScorePhysicalWidth.relativeEndpoints lp ep e1 rL rU long
  have lenp : 0<len := by
    by_contra! stop
    have z : len=0 := Nat.eq_zero_of_le_zero stop
    have p := (div_pos ep (by norm_num : (0:ℝ)<4)).trans_le wL
    change 0<(len:ℝ)/x at p
    simp only [z,Nat.cast_zero,zero_div,lt_irrefl] at p
  have pa : q*k≤2*childY N*(parentV N)^2 := by
    apply det.trans
    have y1 : 1≤childY N := by unfold childY; exact Nat.one_le_pow _ _ (by decide)
    have yy := Nat.mul_le_mul_left 2 y1
    simp only [mul_one] at yy
    exact Nat.mul_le_mul yy (Nat.pow_le_pow_left ranges.widthHigh 2)
  obtain ⟨short,large,leX⟩ := phase q h k x len qp hp kp xp lenp pa
    (ShortScorePhysicalWidth.fieldStrip N h (hB.trans (Nat.mul_le_mul_left _ ranges.widthHigh))) xL wL wU
  have xr : 0<(x:ℝ) := Nat.cast_pos.mpr xp
  have lr : 0<(len:ℝ) := Nat.cast_pos.mpr lenp
  have hr : 0<(h:ℝ) := Nat.cast_pos.mpr hp
  have kr : 0<((h*k:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hp kp)
  have main := log_le_log (rpow_pos_of_pos xr (15/16:ℝ)) large
  have upper := log_le_log kr short
  rw [log_rpow xr] at main upper
  have logLen : (13/16:ℝ)*log (x:ℝ)≤log ((len:ℝ)/((h*k:ℕ):ℝ)) := by
    rw [log_div lr.ne' kr.ne']; linarith only [main,upper]
  have work : c*W N≤log ((len:ℝ)/((h*k:ℕ):ℝ)) := by
    have charge := mul_le_mul_of_nonneg_right (show 256*(c+5)≤slopeScale N from big) (zero_le_one.trans W1)
    rw [id] at charge
    have cc := mul_nonneg cp.le (zero_le_one.trans W1)
    linarith only [charge,cc,W1,xL,logLen]
  have wide : 2*(h*k)≤len := by
    have charge := mul_le_mul_of_nonneg_right (show 256*(c+5)≤slopeScale N from big) (zero_le_one.trans W1)
    rw [id] at charge
    have cc := mul_nonneg cp.le (zero_le_one.trans W1)
    have log2 : log 2≤log ((len:ℝ)/((h*k:ℕ):ℝ)) := by linarith only [charge,cc,W1,xL,logLen,logTwoBound]
    have result := (le_div_iff₀ kr).mp ((log_le_log_iff (by norm_num) (div_pos lr kr)).mp log2)
    exact_mod_cast result
  have hLe : (h:ℝ)≤((h*k:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_right h kp)
  have wH := work.trans (log_le_log (div_pos lr kr) (div_le_div_of_nonneg_left lr.le hr hLe))
  rw [workEqDenominator N (zero_lt_one.trans_le geo.1)] at work wH
  exact ⟨xp,lenp,hn,xL,xU,wL,wU,short,large,leX,wide,work,wH⟩

open SignedCellTransport CoefficientCellLaw BinaryCoefficientLaw PhysicalCoefficientGrid
open CoefficientPhaseLattice FifthSignedRectangle

/-- Geometric data for the actual rounded interval observed along one axis. -/
structure Fit (N : ℕ) (C : ℝ) {k : ℕ} (w : Window k) (h : ℕ) where
  q : ℕ
  b : ℕ
  t : ℝ
  l : ℝ
  step : ℝ
  qp : 0<q
  hp : 0<h
  kp : 0<k
  qY : q≤childY N
  strip : (childV N:ℝ)/2≤b
  box : b≤childV N
  det : q*k≤2*(childV N)^2
  slope0 : 0≤t
  slope1 : t≤1
  height : h≤ShortScorePhysicalWidth.fieldM N*childV N
  lo : ShortScorePhysicalWidth.outer N q h b t/(2*(cutoff N:ℝ)^C)≤l
  hi : l≤ShortScorePhysicalWidth.outer N q h b t
  stepMin : exp (-(ShortDescent.meshCost N))/3≤step
  stepMax : step≤exp (-(ShortDescent.meshCost N))
  start : w.start=⌊l⌋₊+1
  len : w.len=ShortScorePhysicalWidth.integerLength l step
  period : w.period=h*k

namespace Fit
variable {N k h : ℕ} {C : ℝ} {w : Window k}
def x (f : Fit N C w h) := ⌊f.l⌋₊
def d (f : Fit N C w h) := SmoothRatios.Ψ (cutoff N) f.x/f.x
def cap (f : Fit N C w h) :=
  let u := index N f.x
  4*u^8*(8*u)^704*f.d
def residual (f : Fit N C w h) (n : ℕ) :=
  ScalarPopulations.ordinary (cutoff N) n-
    FifthPhaseDiscrepancy.clippedOrdinary N 2048 (cutoff N) f.x w.len h f.d n
end Fit

theorem oneAxis (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (k h K : ℕ) (w : Window k) (f : Fit N C w h),
    0<K → K∣k → h.Coprime K → K≤2*(childV N)^2 →
    ∃ s : PhaseSide N 1 w h, s.x=f.x ∧ s.y=cutoff N ∧ s.d=f.d ∧
      s.residual 2048=f.residual ∧
      energy K (s.profile 2048 K)≤f.d^2*exp (-(79*ShortDescent.rate N)) ∧
      ∀t, ContentProjection.mean (ContentProjection.cell s.x w.len h)
       (fun n => n.gcd K) (ScalarPopulations.ordinary s.y) t≤f.cap := by
  filter_upwards [retainedCell C 1 C0 zero_lt_one, densityFloor rh,
    childEnergyRate rh 1 zero_lt_one, childFullContent rh]
    with N cells density energyBound content
  intro k h K w f Kp dvd cop size
  obtain ⟨xp,lp,hn,xl,xh,rl,rr,m,length,short,_wide,full,unit⟩ :=
    cells f.q h f.b k f.t f.l f.step f.qp f.hp f.kp f.qY f.strip f.box f.slope0 f.slope1 f.height f.det f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at lp rl rr length short full unit
  let s : PhaseSide N 1 w h :=
    ⟨f.x,cutoff N,f.d,f.start,f.period,short,xl,m,length,full,density _ xp xl xh⟩
  have wide := w.wide
  rw [f.period] at wide
  have wideK := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left h (Nat.le_of_dvd f.kp dvd))).trans wide
  refine ⟨s,rfl,rfl,rfl,rfl,?_,?_⟩
  · exact energyBound f.x w.len h K xp f.hp hn Kp size cop wideK xl xh unit rl rr
  · exact content f.x w.len h K xp f.hp hn Kp size cop wideK xl xh rl rr

theorem meshRoom (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    let η := exp (-(ShortDescent.meshCost N))
    0<η ∧ η≤1 ∧ log (1+η)≤C*log (cutoff N:ℝ) := by
  have grows := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Dtop
  filter_upwards [geometry,actualRanges,grows.eventually_ge_atTop (64/C)] with N geo range big
  intro η
  have dp := zero_le_one.trans geo.1
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have scale0 : 0≤ShortDescent.scale N := rpow_nonneg dp _
  have lb := le_mul_of_one_le_right scale0 H1
  change ShortDescent.scale N≤ShortDescent.work N at lb
  change 64/C≤ShortDescent.scale N at big
  have Y : 64/C≤64*secondLog N := by linarith only [big,range.nextLow,lb]
  have yid : log (cutoff N:ℝ)=secondLog N := cutoffLog N
  have m := (div_le_iff₀ Cp).mp Y
  have degree : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have ld : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [degree])
  have m0 : 0≤ShortDescent.meshCost N := by
    unfold ShortDescent.meshCost ShortDescent.rate
    positivity
  have ηp : 0<η := exp_pos _
  have η1 : η≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr m0)
  have p := log_le_sub_one_of_pos (by linarith only [ηp] : 0<1+η)
  rw [yid]
  exact ⟨ηp,η1,by linarith only [m,η1,p,mul_comm C (secondLog N)]⟩

/-- Every mesh cell with the indicated radial index is a fit, including
both reflected signs. This works with the full divided determinant period. -/
theorem meshFit (C : ℝ) (Cp : 0<C) : ∀ᶠ N : ℕ in atTop,
    ∀ (q h b k : ℕ) (t : ℝ), 0<q → 0<h → 0<k → q≤childY N → (childV N:ℝ)/2≤b → b≤childV N →
    q*k≤2*(childV N)^2 → 0≤t → t≤1 → h≤ShortScorePhysicalWidth.fieldM N*childV N →
    let X := ShortScorePhysicalWidth.outer N q h b t
    let η := exp (-(ShortDescent.meshCost N))
    let A := C*log (cutoff N:ℝ)
    let r := ShortScorePhysicalWidth.relativeStep A η
    ∀ i : ℕ, i<ShortScorePhysicalWidth.steps A η →
    ∀ w : Window k, w.start=PhysicalGeometricCells.node X r (i+1)+1 →
    w.len=PhysicalGeometricCells.length X r i → w.period=h*k →
    ∃ f : Fit N C w h, f.x=PhysicalGeometricCells.node X r (i+1) ∧
      f.q=q ∧ f.b=b ∧ f.t=t := by
  filter_upwards [meshRoom C Cp] with N room
  intro q h b k t qp hp kp qY strip box det t0 t1 height X η A r i ii w start len period
  have X0 : 0≤X := by
    dsimp only [X,ShortScorePhysicalWidth.outer]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply mul_nonneg _ (norm_nonneg _)
    apply mul_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) 11)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have yp : 0<(cutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  obtain ⟨_,small,big⟩ := ShortScorePhysicalWidth.equalSteps room.1 room.2.1 room.2.2
  have rp : 0<r := (div_pos room.1 (by norm_num : (0:ℝ)<3)).trans_le small
  let l := PhysicalGeometricCells.level X r (i+1)
  have low := (ShortScorePhysicalWidth.equalBoundary X0 yp room.1 room.2.1 room.2.2).2 i ii
  have upper := PhysicalGeometricCells.down X0 rp (Nat.zero_le (i+1))
  have up : l≤X := by simpa only [l,PhysicalGeometricCells.level,pow_zero,div_one] using upper
  have lo : X/(2*(cutoff N:ℝ)^C)≤l := (div_le_div_of_nonneg_left X0 (rpow_pos_of_pos yp C)
    (le_mul_of_one_le_left (rpow_nonneg yp.le C) (by norm_num : (1:ℝ)≤2))).trans low
  have id : w.len=ShortScorePhysicalWidth.integerLength l r := by
    rw [len]
    dsimp only [PhysicalGeometricCells.length,PhysicalGeometricCells.node,ShortScorePhysicalWidth.integerLength,l]
    rw [PhysicalGeometricCells.edge (X:=X) rp i,mul_comm (1+r)]
  let f : Fit N C w h := ⟨q,b,t,l,r,qp,hp,kp,qY,strip,box,det,t0,t1,
    height,lo,up,small,big,start,id,period⟩
  exact ⟨f,rfl,rfl,rfl,rfl⟩

/-- Convert physical extent and centre bounds to the dimensionless
oscillation radii on each reflected cell. -/
theorem radialCoordinates {N k h : ℕ} {C : ℝ} {w : Window k} (f : Fit N C w h)
    (eta : exp (-(ShortDescent.meshCost N))≤1/2)
    (xp : 0<f.x) (length : (w.len:ℝ)/f.x≤2*exp (-(ShortDescent.meshCost N)))
    (extent : ShortScorePhysicalWidth.outer N f.q h f.b f.t=8*(N.size:ℝ)^11*w.width)
    (center : |w.center|≤ShortScorePhysicalWidth.outer N f.q h f.b f.t) :
    let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
    PhysicalArithmeticRectangle.spread w≤δ ∧
      |PhysicalArithmeticRectangle.coordStart f.kp w|+δ≤32*(N.size:ℝ)^11 := by
  intro δ
  let X := 8*(N.size:ℝ)^11*w.width
  let m := (N.size:ℝ)^11
  let η := exp (-(ShortDescent.meshCost N))
  have x0 : 0≤f.l := by
    by_contra z
    have eq := Nat.floor_of_nonpos (le_of_lt (lt_of_not_ge z))
    change 0<⌊f.l⌋₊ at xp
    omega
  have xX := (Nat.floor_le x0).trans (f.hi.trans_eq extent)
  change (f.x:ℝ)≤X at xX
  have sz := (div_le_iff₀ (Nat.cast_pos.mpr xp : (0:ℝ)<f.x)).mp length
  have rise := mul_le_mul_of_nonneg_left xX (show 0≤2*η by dsimp only [η];positivity)
  have normalized : PhysicalArithmeticRectangle.spread w≤δ := by
    apply (div_le_iff₀ w.wp).mpr
    change (w.len:ℝ)≤16*m*η*w.width
    exact sz.trans (rise.trans_eq (by dsimp only [X,m];ring))
  have one : (1:ℝ)≤f.x := by exact_mod_cast xp
  have start : (w.start:ℝ)≤2*X := by
    rw [f.start,Nat.cast_add,Nat.cast_one]
    change (f.x:ℝ)+1≤2*X
    linarith only [xX,one]
  have uu := congrArg (fun a : ℤ => (a:ℝ)) w.unit
  push_cast at uu
  have sign : |(w.sign:ℝ)|=1 := by rw [←Real.sqrt_sq_eq_abs,pow_two,uu,Real.sqrt_one]
  have absx := abs_sub_le ((w.sign:ℝ)*w.start) 0 w.center
  rw [sub_zero,zero_sub,abs_neg,abs_mul,sign,one_mul,abs_of_nonneg (Nat.cast_nonneg w.start : (0:ℝ)≤w.start)] at absx
  rw [extent] at center
  have c : |PhysicalArithmeticRectangle.coordStart f.kp w|≤24*m := by
    change |((w.sign:ℝ)*w.start-w.center)/w.width|≤_
    rw [abs_div,abs_of_pos w.wp,div_le_iff₀ w.wp]
    dsimp only [X] at start
    dsimp only [m]
    linarith only [absx,center,start]
  have m0 : 0≤m := pow_nonneg (Nat.cast_nonneg _) _
  have small := mul_le_mul_of_nonneg_left eta (mul_nonneg (by norm_num : (0:ℝ)≤16) m0)
  exact ⟨normalized,by change _+16*m*η≤32*m;linarith only [c,small]⟩

theorem axisGeometry (rh : RiemannHypothesis) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (k h : ℕ) (w : Window k) (f : Fit N C w h),
    ShortScorePhysicalWidth.outer N f.q h f.b f.t=8*(N.size:ℝ)^11*w.width →
    |w.center|≤ShortScorePhysicalWidth.outer N f.q h f.b f.t →
    let δ := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
    0≤f.d ∧ f.cap+3*f.d≤f.d*exp (ShortDescent.rate N) ∧
    PhysicalArithmeticRectangle.spread w≤δ ∧
      |PhysicalArithmeticRectangle.coordStart f.kp w|+δ≤32*(N.size:ℝ)^11 := by
  have sep := Dtop.eventually (TiltedLimits.powers 4096 (1/3) 1 (by norm_num))
  filter_upwards [retainedCell C 1 C0 zero_lt_one,densityFloor rh,
    saddleIndex,FifthFittedRectangle.capReserve,geometry,sep] with N cells density indices pay geo sep
  intro k h w f extent center δ
  obtain ⟨xp,_,_,xl,xh,_,rr,_,_,_,_,_,_⟩ := cells f.q h f.b k f.t f.l f.step f.qp f.hp f.kp f.qY f.strip f.box
    f.slope0 f.slope1 f.height f.det f.lo f.hi f.stepMin f.stepMax
  rw [←f.len] at rr
  have dz : 0≤f.d := (exp_pos _).le.trans (density _ xp xl xh)
  obtain ⟨lo,hi,_⟩ := indices _ xl xh
  have dp := zero_le_one.trans geo.1
  let u := index N f.x
  change ShortDescent.scale N≤4096*u at lo
  change u≤256*ShortDescent.scale N at hi
  have s0 : 0≤ShortDescent.scale N := rpow_nonneg dp _
  have u0 : 0≤u := by linarith only [s0,lo]
  rw [rpow_one] at sep
  change 4096*ShortDescent.scale N≤D N at sep
  have paid := pay u u0 (by linarith only [s0,hi,sep])
  have cap := mul_le_mul_of_nonneg_right paid dz
  have price : f.cap+3*f.d≤f.d*exp (ShortDescent.rate N) := by
    change 4*u^8*(8*u)^704*f.d+3*f.d≤_
    nlinarith only [cap,mul_comm (exp (ShortDescent.rate N)) f.d]
  have R1 : 1≤ShortDescent.rate N := one_le_rpow geo.1 (by norm_num)
  have degree : (3:ℝ)≤mainDegree N := by exact_mod_cast (ActualFieldDegree.rounding _).2.1
  have ld : 0≤log (100*(mainDegree N:ℝ)) := log_nonneg (by linarith only [degree])
  have angles := mul_nonneg (rpow_nonneg dp (1/6:ℝ)) (sq_nonneg (lam N))
  have cost : (1:ℝ)≤ShortDescent.meshCost N := by
    change 1≤1000*ShortDescent.rate N+_+_
    linarith only [ld,angles,R1,mul_assoc (2:ℝ) ((D N)^(1/6:ℝ)) ((lam N)^2)]
  have eta : exp (-(ShortDescent.meshCost N))≤1/2 := by
    have big : (2:ℝ)≤exp (ShortDescent.meshCost N) := by
      linarith only [cost,add_one_le_exp (ShortDescent.meshCost N)]
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) big
  exact ⟨dz,price,radialCoordinates f eta xp rr extent center⟩

theorem determinantSize {N : ℕ} (g : Geometry) (n : ℕ) (r : Root g n) (bound : g.width≤childV N) :
    r.k.natAbs≤2*(childV N)^2 := by
  let V := (childV N:ℝ)
  have p (x y : ℤ) (xx : |(x:ℝ)|≤g.width) (yy : |(y:ℝ)|≤g.width) : |((x*y:ℤ):ℝ)|≤V^2 := by
    rw [Int.cast_mul,abs_mul,pow_two]
    exact mul_le_mul (xx.trans bound) (yy.trans bound) (abs_nonneg _) (Nat.cast_nonneg _)
  have det := abs_sub_le ((g.a:ℝ)*g.B) 0 ((g.A:ℝ)*g.b)
  simp only [sub_zero,zero_sub,abs_neg] at det
  have p₁ := p _ _ g.ba g.bB
  have p₂ := p _ _ g.bA g.bb
  rw [Int.cast_mul] at p₁ p₂
  have eq := congrArg (fun z : ℤ => |(z:ℝ)|) r.detEq
  change |((g.a*g.B-g.A*g.b:ℤ):ℝ)|=|((r.q*r.k:ℤ):ℝ)| at eq
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,abs_mul,abs_of_pos (Int.cast_pos.mpr r.qpos : (0:ℝ)<r.q)] at eq
  have q1 : (1:ℝ)≤r.q := by exact_mod_cast r.qpos
  have k := le_mul_of_one_le_left (abs_nonneg (r.k:ℝ)) q1
  have endcap : |(r.k:ℝ)|≤2*V^2 := by linarith only [k,p₁,p₂,eq,det]
  rw [←Int.cast_abs,←Nat.cast_natAbs] at endcap
  dsimp only [V] at endcap
  exact_mod_cast endcap

set_option maxHeartbeats 1900000 in
/-- Actual Gaussian-weighted ordinary residual on a nonthin physical
fifth-source rectangle. Every analytic cap is paid in the conclusion. -/
theorem gaussian (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (C : ℝ) (C0 : 0≤C) :
    ∀ᶠ N : ℕ in atTop,∀ (g : Geometry) (n : ℕ) (r : Root g n) (a : Input g n r)
    (_form : PhysicalCommonContent.FieldForm g n r a), g.width≤childV N →
    a.h.natAbs.Coprime a.x.natAbs → a.h'.natAbs.Coprime a.y.natAbs →
    |(g.a:ℝ)/g.b|≤11/12 → |(g.A:ℝ)/g.B|≤11/12 →
    1/(ShortDescent.angleBins N:ℝ)≤|(g.A:ℝ)/g.B-(g.a:ℝ)/g.b| →
    ∀ (I : leftInterval g n r a) (J : rightInterval g n r a)
    (L : Fit N C (leftWindow g n r a I) a.h.natAbs)
    (V : Fit N C (rightWindow g n r a J) a.h'.natAbs),
    let l := leftWindow g n r a I
    let v := rightWindow g n r a J
    let X := ShortScorePhysicalWidth.outer N L.q a.h.natAbs L.b L.t
    let Y := ShortScorePhysicalWidth.outer N V.q a.h'.natAbs V.b V.t
    X=8*(N.size:ℝ)^11*l.width → |l.center|≤X → Y=8*(N.size:ℝ)^11*v.width → |v.center|≤Y →
    let P := PhysicalCellCover.ground g n r a I J
    let W := PhysicalCoefficientGrid.weight g n r a
    let F := tests g n r a L.residual V.residual
    |(∑ p∈P,W p*F (CoefficientRectangles.point g n r p))/(∑ p∈P,W p)|
      ≤74*L.d*V.d*exp (-(79*ShortDescent.rate N)) := by
  filter_upwards [oneAxis rh C C0,axisGeometry rh C C0,ShortDescent.fifthOscillation,
    FifthSignedRectangle.nativeGaussian grh 2048 1 (by norm_num) zero_lt_one,geometry]
    with N axis geo osc combine sched
  intro g n r a form width unit₁ unit₂ slope₁ slope₂ gap I J L V l v X Y ext₁ center₁ ext₂ center₂ P W F
  obtain ⟨K,b,Kp,split,cop₁,cop₂,supp₁,supp₂⟩ := FifthFittedRectangle.sharedSplit g n r a form
  have dvd : K∣r.k.natAbs := ⟨b,split⟩
  have size := (Nat.le_of_dvd (Int.natAbs_pos.mpr (kNonzero g n r)) dvd).trans (determinantSize g n r width)
  obtain ⟨left,_,_,ld,leq,en₁,cap₁⟩ := axis _ _ K l L Kp dvd cop₁ size
  obtain ⟨right,_,_,vd,veq,en₂,cap₂⟩ := axis _ _ K v V Kp dvd cop₂ size
  obtain ⟨dl,ml,ds₁,ra₁⟩ := geo _ _ l L ext₁ center₁
  obtain ⟨dv,mv,ds₂,ra₂⟩ := geo _ _ v V ext₂ center₂
  let R := ShortDescent.rate N
  let rad := 32*(N.size:ℝ)^11
  let spread := 16*(N.size:ℝ)^11*exp (-(ShortDescent.meshCost N))
  let ε := 2*(Real.pi*(10*rad*spread/(sinAngle g n)^2))
  have rad0 : 0≤rad := mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)
  have sp0 : 0≤spread := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg _) _)) (exp_pos _).le
  have e0 : 0≤ε := mul_nonneg (by norm_num) (mul_nonneg Real.pi_pos.le
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) rad0) sp0) (sq_nonneg _)))
  have tiny : ε≤exp (-(999*R)) := by
    convert osc g n _ _ rad spread rfl rfl slope₁ slope₂ gap rad0 le_rfl sp0 le_rfl using 1; ring
  have R1 : 1≤R := one_le_rpow sched.1 (by norm_num)
  have small : ε<1 := tiny.trans_lt (exp_lt_one_iff.mpr (by linarith only [R1]))
  have cov := combine g n r a form K b Kp split cop₁ cop₂ supp₁ supp₂ unit₁ unit₂ I J left right _ _ L.cap V.cap
    rad spread en₁ en₂ cap₁ cap₂ ds₁ ds₂ ra₁ ra₂ small
  rw [leq,veq] at cov
  unfold PhaseSide.error at cov
  rw [ld,vd] at cov
  have product := FifthSignedRectangle.fittedProduct L.d V.d R dl dv (zero_le_one.trans R1)
  have A := (mul_le_mul_of_nonneg_left product (by norm_num : (0:ℝ)≤9)).trans_eq
    (show 9*(4*L.d*V.d*exp (-(79*R)))=36*L.d*V.d*exp (-(79*R)) by ring)
  have v0 : 0≤V.cap+3*V.d := by dsimp only [Fit.cap];positivity
  exact cov.trans (FifthFittedRectangle.mixPrice dl dv R1 e0 tiny A v0 ml mv)

open FifthIncoming

/-- Exact untagged point geometry. The same numerator is used in the
rational histogram, linear coefficient multiplier and incoming mark. -/
structure PointData (q y M V Q r : ℕ) (s : ZMod q) (v : ℕ×ℕ) : Prop where
  positive : 0<v.1
  below : v.1<v.2
  primitive : v.1.Coprime v.2
  strip : 12*v.1≤11*v.2
  denominator : v.2∈childDenominators V
  slope : (v.1:ZMod q)=s*(v.2:ZMod q)
  heightPositive : 0<FifthSourceIdealPair.rationalHeight Q r v
  heightEquation : Q*v.1+FifthSourceIdealPair.rationalHeight Q r v=r*v.2
  heightLower : M*V≤16*FifthSourceIdealPair.rationalHeight Q r v
  heightUpper : 8*FifthSourceIdealPair.rationalHeight Q r v≤M*V
  smooth : SmoothIntervals.smooth y (FifthSourceIdealPair.rationalHeight Q r v)

theorem pointData {q y M V Q r : ℕ} (s : ZMod q)
    (hq : Q∈fieldPrimes M) (hr : r∈offsets M) {v : ℕ×ℕ} (hv : v∈childBox q y M V Q r s) :
    PointData q y M V Q r s v := by
  obtain ⟨box,hv⟩ := mem_filter.mp hv
  have hb := (mem_product.mp box).2
  obtain ⟨lt,lo,hi,smooth,prim,slope⟩ := hv
  let p := FifthSourceIdealPair.rationalHeight Q r v
  change M*V≤16*p at lo
  change 8*p≤M*V at hi
  have pp : 0<p := Nat.sub_pos_of_lt lt
  have eq : Q*v.1+p=r*v.2 := Nat.add_sub_of_le lt.le
  have raw : v∈RationalPointInverse.raw q Q r 1 V s {p} (childDenominators V) := by
    have rp : 1≤r := (Nat.zero_le _).trans_lt (mem_Ioc.mp hr).1
    have range := (mem_range.mp (mem_product.mp box).1).trans_le
      ((Nat.le_mul_of_pos_left V rp).trans (Nat.le_succ _))
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr range,hb⟩,?_,?_,slope⟩
    · simp [PhysicalRationalHistogram.numerator,p,FifthSourceIdealPair.rationalHeight]
    · simpa [PhysicalRationalHistogram.numerator,p,FifthSourceIdealPair.rationalHeight] using eq
  obtain ⟨ap,ab,_,strip⟩ := rawPointRange s hq hr {p} (childDenominators V) (subset_refl _)
    (fun z hz => by rw [mem_singleton.mp hz];exact ⟨lo,hi⟩) raw
  exact ⟨ap,ab,prim,strip,hb,slope,pp,eq,lo,hi,smooth⟩

theorem childPairDeterminant {q y M V Q r : ℕ} (s : ZMod q) {v w : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w) (vw : v≠w) :
    sourceDet v w≠0 ∧ (q:ℤ)∣sourceDet v w := by
  constructor
  · intro hz
    have eq : v.1*w.2=w.1*v.2 := by
      have e := sub_eq_zero.mp hz
      exact_mod_cast e
    have d₁ : v.2∣w.2 := hv.primitive.symm.dvd_of_dvd_mul_left ⟨w.1,eq.trans (mul_comm _ _)⟩
    have d₂ : w.2∣v.2 := hw.primitive.symm.dvd_of_dvd_mul_left ⟨v.1,eq.symm.trans (mul_comm _ _)⟩
    have same := Nat.dvd_antisymm d₁ d₂
    rw [←same] at eq
    exact vw (Prod.ext (Nat.eq_of_mul_eq_mul_right ((Nat.zero_le _).trans_lt hv.below) eq) same)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    unfold sourceDet
    push_cast
    rw [hv.slope,hw.slope]
    ring

theorem stepHeight {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (vdata : PointData q y M V Q r s v) :
    FifthSourceUnit.step Q r v=2*(FifthSourceIdealPair.rationalHeight Q r v:ℤ) := by
  have eq : (Q:ℤ)*v.1+(FifthSourceIdealPair.rationalHeight Q r v:ℤ)=(r:ℤ)*v.2 := by
    exact_mod_cast vdata.heightEquation
  unfold FifthSourceUnit.step FifthSourceIdealPair.multiplier
  linarith only [eq]

theorem stepPositive {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (vdata : PointData q y M V Q r s v) :
    0<FifthSourceUnit.step Q r v := by
  rw [stepHeight vdata]
  exact mul_pos (by norm_num) (Int.natCast_pos.mpr vdata.heightPositive)

theorem stepBound {q y M V Q r : ℕ} {s : ZMod q} {v : ℕ×ℕ} (vdata : PointData q y M V Q r s v) :
    (FifthSourceUnit.step Q r v).natAbs≤M*V := by
  rw [stepHeight vdata,Int.natAbs_mul]
  have h := vdata.heightUpper
  have cap : 2*FifthSourceIdealPair.rationalHeight Q r v≤M*V := by omega
  exact cap

theorem childDenominatorUnit {q y M V Q r : ℕ} [Fact q.Prime] (qv : V<q) {s : ZMod q} {v : ℕ×ℕ}
    (h : PointData q y M V Q r s v) : v.2.Coprime q :=
  primeCoprime (denominatorData h.denominator).1 Fact.out ((denominatorLe h.denominator).trans_lt qv)

theorem childPointSlope {q y M V Q r : ℕ} [Fact q.Prime] (qv : V<q) {s : ZMod q} {v : ℕ×ℕ}
    (h : PointData q y M V Q r s v) : FieldIncidences.slope q v=s.val := by
  have nz : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr (childDenominatorUnit qv h)).ne_zero
  unfold FieldIncidences.slope
  rw [h.slope,mul_assoc,mul_inv_cancel₀ nz,mul_one]

theorem childMultiplierModUnit {q y M V Q r : ℕ} [Fact q.Prime] (q2 : 2<q) (qv : V<q)
    {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    (FifthSourceIdealPair.multiplier Q r v:ZMod q)≠0 := by
  have bu := (ZMod.isUnit_iff_coprime v.2 q).mpr (childDenominatorUnit qv hv)
  have z2 : (2:ZMod q)≠0 := fun h => (not_le.mpr q2)
    (Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 q).mp h))
  have nz : ((Q:ZMod q)*s-r)≠0 := sub_ne_zero.mpr (Ne.symm hs)
  have mul : (FifthSourceIdealPair.multiplier Q r v:ZMod q)=2*(((Q:ZMod q)*s-r)*v.2) := by
    unfold FifthSourceIdealPair.multiplier
    push_cast
    rw [hv.slope]
    ring
  rw [mul]
  exact mul_ne_zero z2 (mul_ne_zero nz bu.ne_zero)

theorem childMultiplierUnit {q y M V Q r : ℕ} [Fact q.Prime] (q2 : 2<q) (qv : V<q)
    {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    IsCoprime (q:ℤ) (FifthSourceIdealPair.multiplier Q r v) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  apply (Fact.out : q.Prime).coprime_iff_not_dvd.mpr
  intro dv
  exact childMultiplierModUnit q2 qv hs hv
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.ofNat_dvd_left.mpr dv))

def childRoot {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : V<q) {s : ZMod q} (hs : admissible q Q r s) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) : ScalarConditioned.Root :=
  FifthSourceIdealPair.makeRoot q (FieldIncidences.evaluation f v) (FifthSourceIdealPair.multiplier Q r v)
    (childMultiplierModUnit q2 qv hs hv) (childMultiplierUnit q2 qv hs hv)

theorem actualGeometry {q y M V Q r : ℕ} {s : ZMod q} {v w : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w) (vw : v≠w)
    {σ : ℝ} (σp : 1≤σ) (flat : GaussianFibres.thetaError (σ/(sqrt 6*(V:ℝ)^2))<1) :
    ∃ g : BinaryCoefficientLaw.Geometry,
      g.a=(v.1:ℤ) ∧ g.b=(v.2:ℤ) ∧ g.A=(w.1:ℤ) ∧ g.B=(w.2:ℤ) ∧ g.σ=σ ∧ g.width=V := by
  obtain ⟨u₁,u₂,one⟩ := hv.primitive.isCoprime
  obtain ⟨u₃,u₄,two⟩ := hw.primitive.isCoprime
  have bp := (Nat.zero_le _).trans_lt hv.below
  have cp := (Nat.zero_le _).trans_lt hw.below
  have vb := denominatorLe hv.denominator
  have wb := denominatorLe hw.denominator
  have bound {a : ℕ} (le : a≤V) : |((a:ℤ):ℝ)|≤V := by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg a)]
    exact Nat.cast_le.mpr le
  refine ⟨⟨v.1,v.2,w.1,w.2,u₁,u₂,u₃,u₄,Int.natCast_ne_zero.mpr bp.ne',
      Int.natCast_ne_zero.mpr cp.ne',one,two,(childPairDeterminant s hv hw vw).1,
      σ,V,σp,Nat.cast_pos.mpr (bp.trans_le vb),bound (hv.below.le.trans vb),
      bound vb,bound (hw.below.le.trans wb),bound wb,flat⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def childConstantCoefficients (n : ℕ) (c : ℤ) (i : Fin (n+2)) : ℤ := if i=0 then c else 0

private theorem childConstantEvaluation (n : ℕ) (v : ℕ×ℕ) (c : ℤ) :
    ScalarCoefficientPlane.target n v.1 v.2 (childConstantCoefficients n c)=c*(v.2:ℤ)^(n+1) := by
  unfold ScalarCoefficientPlane.target EvaluationPlane.homogeneous childConstantCoefficients
  rw [sum_eq_single (0:Fin (n+2))]
  · simp
  · intro i _ unequal
    simp [unequal]
  · simp

/-- An admissible incoming root gives a common lattice anchor for two
untagged child points. The anchor uses a single constant coefficient;
the random coefficients remain those of the conditioned original law. -/
theorem commonRootInput {n q y M V Q r : ℕ} [Fact q.Prime] (f : FieldIncidences.Form (n+2))
    (q2 : 2<q) (qv : V<q)
    (s : ZMod q) (hs : admissible q Q r s) {v w : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w)
    (g : Geometry) (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ))) :
    ∃ (root : Root g n) (a : Input g n root),
      root.q=(q:ℤ) ∧ a.F=FieldIncidences.evaluation f v ∧ a.F'=FieldIncidences.evaluation f w ∧
      a.h=FifthSourceUnit.step Q r v ∧ a.h'=FifthSourceUnit.step Q r w ∧
      FieldIncidences.isRoot (sampledForm Q r f (VectorCoefficientLaw.listed root.base)) q s.val := by
  have la : g.a=(v.1:ℤ) := congrArg Prod.fst left
  have lb : g.b=(v.2:ℤ) := congrArg Prod.snd left
  have ra : g.A=(w.1:ℤ) := congrArg Prod.fst right
  have rb : g.B=(w.2:ℤ) := congrArg Prod.snd right
  have eqDet : PairGeometry.det g.a g.b g.A g.B=FifthIncoming.sourceDet v w := by
    rw [la,lb,ra,rb]
    rfl
  have distinct : v≠w := by
    intro same
    have det := g.distinct
    change PairGeometry.det g.a g.b g.A g.B≠0 at det
    exact det (by rw [eqDet,same];simp [FifthIncoming.sourceDet])
  have detDvd := (childPairDeterminant s hv hw distinct).2
  let leftRoot := childRoot f q2 qv hs hv
  have leftB := childDenominatorUnit qv hv
  have rightB := childDenominatorUnit qv hw
  have b0 : (v.2:ZMod q)≠0 := ((ZMod.isUnit_iff_coprime _ _).mpr leftB).ne_zero
  let c₀ : ℤ := ((((leftRoot.j₀:ZMod q)/(v.2:ZMod q)^(n+1)).val):ℕ)
  let C := childConstantCoefficients n c₀
  let F := sampledForm Q r f (VectorCoefficientLaw.listed C)
  have castC : (c₀:ZMod q)=(leftRoot.j₀:ZMod q)/(v.2:ZMod q)^(n+1) := by
    simp only [c₀,Int.cast_natCast,ZMod.natCast_zmod_val]
  have same : (ScalarCoefficientPlane.target n v.1 v.2 C:ZMod q)=(leftRoot.j₀:ZMod q) := by
    rw [childConstantEvaluation]
    push_cast
    rw [castC,div_mul_cancel₀ _ (pow_ne_zero _ b0)]
  have rootEq : FieldIncidences.evaluation f v+FifthSourceIdealPair.multiplier Q r v*leftRoot.j₀=(q:ℤ)*leftRoot.x₀ := by
    simpa only [leftRoot,childRoot,FifthSourceIdealPair.makeRoot] using leftRoot.base
  have modEq := congrArg (fun z : ℤ => (z:ZMod q)) rootEq
  push_cast at modEq
  rw [ZMod.natCast_self,zero_mul] at modEq
  have leftDvd : (q:ℤ)∣FieldIncidences.evaluation F v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change (FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) v:ZMod q)=0
    rw [FifthSourceIdealPair.listedObservation,Int.cast_add,Int.cast_mul,same]
    exact modEq
  have known : FieldIncidences.isRoot F q s.val := by
    rw [←childPointSlope qv hv]
    exact (FieldIncidences.rootAtSlope F v leftB).mp (Int.ofNat_dvd_left.mp leftDvd)
  have rightDvd : (q:ℤ)∣FieldIncidences.evaluation F w := by
    apply Int.ofNat_dvd_left.mpr
    apply (FieldIncidences.rootAtSlope F w rightB).mpr
    rwa [childPointSlope qv hw]
  let root : Root g n := ⟨(q:ℤ),FifthIncoming.sourceDet v w/(q:ℤ),
    Int.natCast_pos.mpr (Fact.out : q.Prime).pos,
    eqDet.trans (Int.mul_ediv_cancel' detDvd).symm,C⟩
  let z := FieldIncidences.evaluation F v
  let z' := FieldIncidences.evaluation F w
  have observeLeft : z=FieldIncidences.evaluation f v-FifthSourceUnit.step Q r v*CoefficientPhaseLattice.left g n root.base := by
    change FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) v=_
    rw [FifthSourceIdealPair.listedObservation]
    unfold FifthSourceUnit.step CoefficientPhaseLattice.left
    rw [la,lb]
    change _=FieldIncidences.evaluation f v-(-FifthSourceIdealPair.multiplier Q r v)*ScalarCoefficientPlane.target n v.1 v.2 C
    ring
  have observeRight : z'=FieldIncidences.evaluation f w-FifthSourceUnit.step Q r w*CoefficientPhaseLattice.right g n root.base := by
    change FieldIncidences.evaluation (sampledForm Q r f (VectorCoefficientLaw.listed C)) w=_
    rw [FifthSourceIdealPair.listedObservation]
    unfold FifthSourceUnit.step CoefficientPhaseLattice.right
    rw [ra,rb]
    change _=FieldIncidences.evaluation f w-(-FifthSourceIdealPair.multiplier Q r w)*ScalarCoefficientPlane.target n w.1 w.2 C
    ring
  have bpos : 0<g.b := by
    rw [lb]
    exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt hv.below)
  have Bpos : 0<g.B := by
    rw [rb]
    exact Int.natCast_pos.mpr ((Nat.zero_le _).trans_lt hw.below)
  refine ⟨root,⟨bpos,Bpos,_,_,_,_,stepPositive hv,stepPositive hw,z/root.q,z'/root.q,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,known⟩
  · exact observeLeft.symm.trans (Int.mul_ediv_cancel' leftDvd).symm
  · exact observeRight.symm.trans (Int.mul_ediv_cancel' rightDvd).symm

open FifthSourceIdealPair (rationalHeight multiplier homogeneousScale castEvaluation)

theorem childDenominatorHeight {q y M V Q r : ℕ} (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (s : ZMod q)
    {v : ℕ×ℕ} (hv : PointData q y M V Q r s v) :
    v.2.Coprime (rationalHeight Q r v) := by
  have ap := hv.positive
  have ab := hv.below
  have hb := hv.denominator
  have pb := (denominatorData hb).1
  letI : Fact v.2.Prime := ⟨pb⟩
  have bQ := (denominatorLe hb).trans_lt (Vc.trans_lt (fieldPrimeData hQ).2.1)
  have qn : (Q:ZMod v.2)≠0 := FifthWindowCase.primeUnit (fieldPrimeData hQ).1 bQ
  have an : (v.1:ZMod v.2)≠0 := fun h =>
    (not_le.mpr ab) (Nat.le_of_dvd ap ((ZMod.natCast_eq_zero_iff _ _).mp h))
  apply pb.coprime_iff_not_dvd.mpr
  intro dv
  have h := congrArg (fun a : ℕ => (a:ZMod v.2)) hv.heightEquation
  push_cast at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr dv,ZMod.natCast_self,add_zero,mul_zero] at h
  exact mul_ne_zero qn an h

theorem childBaseUnit {d q y M V Q r A B : ℕ} (a : A.Prime) (b : B.Prime)
    (sizeA : M*V<8*A) (sizeB : M*V<8*B) (Vc : V≤3*M/4)
    (hQ : Q∈fieldPrimes M) (s : ZMod q) {v : ℕ×ℕ}
    (hv : PointData q y M V Q r s v) (f : Fin (d+1)→ℤ)
    (anchor : FieldIncidences.evaluation f (r,Q)=(A*B:ℕ))
    (parity : IsCoprime (FieldIncidences.evaluation f v) (2:ℤ)) :
    IsCoprime (FieldIncidences.evaluation f v) (multiplier Q r v) := by
  let g := rationalHeight Q r v
  let F := FieldIncidences.evaluation f v
  have gp := hv.heightPositive
  have geq := hv.heightEquation
  have size := hv.heightUpper
  have ga : g<A := by omega
  have gb : g<B := by omega
  have nc : (A*B).Coprime g := Nat.coprime_mul_iff_left.mpr
    ⟨a.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gp ga),
     b.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt gp gb)⟩
  have bv := childDenominatorHeight Vc hQ s hv
  have reg : (Q:ZMod g)*(v.1:ZMod g)=(r:ZMod g)*v.2 := by
    have h := congrArg (fun a : ℕ => (a:ZMod g)) geq
    push_cast at h
    simpa only [ZMod.natCast_self,add_zero] using h
  have lifted :
      (Q:ZMod g)^d*(F:ZMod g)=(v.2:ZMod g)^d*(FieldIncidences.evaluation f (r,Q):ZMod g) := by
    dsimp only [F]
    rw [castEvaluation,castEvaluation,←homogeneousScale,←homogeneousScale,reg]
    dsimp only [Prod.fst,Prod.snd]
    rw [mul_comm (Q:ZMod g) v.2,mul_comm (r:ZMod g) v.2]
  have dc : ((g:ℤ)∣(Q:ℤ)^d*F-(v.2:ℤ)^d*(A*B:ℕ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [lifted,anchor]
    push_cast
    ring
  obtain ⟨k,hk⟩ := dc
  have weighted : IsCoprime ((v.2:ℤ)^d*(A*B:ℕ)) (g:ℤ) :=
    (bv.isCoprime.pow_left).mul_left nc.isCoprime
  obtain ⟨u,w,eq⟩ := weighted
  have unit : IsCoprime F (g:ℤ) := by
    refine ⟨u*(Q:ℤ)^d,w-u*k,?_⟩
    linear_combination eq+u*hk
  have mh : multiplier Q r v=-(2*(g:ℤ)) := by
    have z : (Q:ℤ)*v.1+(g:ℤ)=(r:ℤ)*v.2 := by exact_mod_cast geq
    unfold multiplier
    linarith only [z]
  rw [mh]
  exact (parity.mul_right unit).neg_right

theorem childUnitsAndForm {n q y M V Q r A B : ℕ} (ap : A.Prime) (bp : B.Prime)
    (sizeA : M*V<8*A) (sizeB : M*V<8*B) (Vc : V≤3*M/4) (hQ : Q∈fieldPrimes M) {s : ZMod q}
    {v w : ℕ×ℕ} (hv : PointData q y M V Q r s v) (hw : PointData q y M V Q r s w)
    (f : FieldIncidences.Form (n+2)) (anchor : FieldIncidences.evaluation f (r,Q)=(A*B:ℕ))
    (binary : Irreducible (baseForm 2 f)) (monic : (baseForm 2 f).Monic)
    (degree : (baseForm 2 f).natDegree=n+2) (g : Geometry) (root : Root g n) (a : Input g n root)
    (left : (g.a,g.b)=((v.1:ℤ),(v.2:ℤ))) (right : (g.A,g.B)=((w.1:ℤ),(w.2:ℤ)))
    (eval₁ : a.F=FieldIncidences.evaluation f v) (eval₂ : a.F'=FieldIncidences.evaluation f w)
    (step₁ : a.h=FifthSourceUnit.step Q r v) (step₂ : a.h'=FifthSourceUnit.step Q r w) :
    a.h.natAbs.Coprime a.x.natAbs ∧ a.h'.natAbs.Coprime a.y.natAbs ∧
      ∃ form : PhysicalCommonContent.FieldForm g n root a, form.fixed=CoefficientPhaseLattice.form (n+2) f ∧
        form.s= -2*(Q:ℤ) ∧ form.t=2*(r:ℤ) := by
  have one := childBaseUnit ap bp sizeA sizeB Vc hQ s hv f anchor
    (FifthSourceUnit.binaryParity f v hv.primitive (by omega) binary monic degree)
  have two := childBaseUnit ap bp sizeA sizeB Vc hQ s hw f anchor
    (FifthSourceUnit.binaryParity f w hw.primitive (by omega) binary monic degree)
  have xUnit : IsCoprime a.F a.h := by rw [eval₁,step₁,FifthSourceUnit.step];exact one.neg_right
  have yUnit : IsCoprime a.F' a.h' := by rw [eval₂,step₂,FifthSourceUnit.step];exact two.neg_right
  exact ⟨FifthSourceUnit.dividedUnit a.base₁ xUnit,FifthSourceUnit.dividedUnit a.base₂ yUnit,
    FifthSourceUnit.fixedField g root a f Q r v w left right eval₁ eval₂ step₁ step₂,rfl,rfl,rfl⟩

/-- The root and divided determinant remain the two distinct factors
of the original physical determinant. Their product uses the child width. -/
theorem fullDeterminantSize (g : Geometry) (n : ℕ) (root : Root g n) (V : ℕ) (bound : g.width≤V) :
    root.q.natAbs*root.k.natAbs≤2*V^2 := by
  have p (x y : ℤ) (xx : |(x:ℝ)|≤g.width) (yy : |(y:ℝ)|≤g.width) : |((x*y:ℤ):ℝ)|≤(V:ℝ)^2 := by
    rw [Int.cast_mul,abs_mul,pow_two]
    exact mul_le_mul (xx.trans bound) (yy.trans bound) (abs_nonneg _) (Nat.cast_nonneg _)
  have det := abs_sub_le ((g.a:ℝ)*g.B) 0 ((g.A:ℝ)*g.b)
  simp only [sub_zero,zero_sub,abs_neg] at det
  have p₁ := p _ _ g.ba g.bB
  have p₂ := p _ _ g.bA g.bb
  rw [Int.cast_mul] at p₁ p₂
  have eq := congrArg (fun z : ℤ => |(z:ℝ)|) root.detEq
  change |((g.a*g.B-g.A*g.b:ℤ):ℝ)|=|((root.q*root.k:ℤ):ℝ)| at eq
  rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,abs_mul] at eq
  have endcap : |(root.q:ℝ)| * |(root.k:ℝ)|≤2*(V:ℝ)^2 := by linarith only [p₁,p₂,eq,det]
  rw [←Int.cast_abs,←Nat.cast_natAbs,←Int.cast_abs,←Nat.cast_natAbs] at endcap
  exact_mod_cast endcap

end FifthChildAlgebra
