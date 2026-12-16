module

public import FifthChildSchedule

@[expose] public section

/-! Astra 6.2. Uniform scale margins along the original and shortened
high prefixes of the same fifth-window field. -/
noncomputable section
namespace FifthHighBoxes
open Filter Real IntegerInputScales FifthWindowCase FifthChildAlgebra
open scoped Topology Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 1700000

def high (N e : ℕ) : Prop :=
  ⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N<e ∨ ShortDescent.boundary N<e

def E (e : ℕ) : ℝ := (e:ℝ)*log 2
def nextBits (N e : ℕ) := ShortDescent.proposed N e (61/50)
def nextCutoff (N e : ℕ) := 2^nextBits N e
def width (N e : ℕ) := 2^boxBits e (baseBits N)

private theorem bitLog : ∀ᶠ N : ℕ in atTop, (N.size.size:ℝ)≤7*lam N := by
  filter_upwards [IntegerInputScales.geometry,InputDegreeScale.logTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0:ℕ)] with N geo large np
  have jp : 0<N.size := Nat.size_pos.mpr np
  have l := IntegerInputScales.logSize np
  have size : (N.size:ℝ)≤3*log (N:ℝ) := by linarith only [large,l]
  have top := log_le_log (Nat.cast_pos.mpr jp : (0:ℝ)<N.size) size
  rw [log_mul (by norm_num) (zero_lt_one.trans_le large).ne'] at top
  have logs : log (N.size:ℝ)≤3*lam N := by
    change log (N.size:ℝ)≤log 3+lam N at top
    linarith only [top,geo.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  linarith only [logs,IntegerInputScales.logSize jp,geo.2.1]

theorem highLower : ∀ᶠ N : ℕ in atTop,∀e : ℕ,high N e →
    (D N)^(1/6:ℝ)*H N/2≤E e := by
  have tL := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  have dL := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).1.eventually
    (lt_mem_nhds (by norm_num : (4/5:ℝ)<83/100))
  have poly := Dtop.eventually (TiltedLimits.polylog 24 1 (by norm_num : (0:ℝ)<1/6))
  filter_upwards [FifthOwnRationalPopulation.mainRanges,bitLog,geometry,dL,tL,poly,eventually_gt_atTop (0:ℕ)]
    with N main bits geo dL tL poly np
  intro e active
  let a := (D N)^(1/6:ℝ)
  let T := (timeBits N:ℝ)*log 2
  have g := zero_lt_one.trans_le geo.1
  have ap : 0<a := rpow_pos_of_pos g _
  have eq : a^2=slopeScale N := by
    rw [pow_two]
    change (D N)^(1/6:ℝ)*(D N)^(1/6:ℝ)=(D N)^(1/3:ℝ)
    rw [←rpow_add g];norm_num
  have hp : 0<H N := mul_pos (rpow_pos_of_pos g _) (zero_lt_one.trans_le geo.2.1)
  have dp : 0<(mainDegree N:ℝ) := Nat.cast_pos.mpr ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
  have tl : (4/5:ℝ)*H N≤T := by
    have a : (4/5:ℝ)<T/H N := by simpa only [T,timeBits,Nat.cast_mul,mainDegree] using tL
    exact ((lt_div_iff₀ hp).mp a).le
  have dl : (4/5:ℝ)*slopeScale N≤mainDegree N := by
    have a : (4/5:ℝ)<(mainDegree N:ℝ)/slopeScale N := dL
    exact ((lt_div_iff₀ (rpow_pos_of_pos g _)).mp a).le
  have lp : 0<log 2 := log_pos (by norm_num)
  rcases active with original|shortened
  · have s : (4/5:ℝ)*a≤sqrt (mainDegree N:ℝ) := by
      apply (le_sqrt (mul_nonneg (by norm_num) ap.le) dp.le).mpr
      rw [mul_pow,eq]
      linarith only [dl,(rpow_nonneg g.le (1/3:ℝ))]
    have prod := mul_le_mul (s.trans (Nat.le_ceil _)) tl (by positivity : 0≤(4/5:ℝ)*H N)
      (Nat.cast_nonneg ⌈sqrt (mainDegree N:ℝ)⌉₊)
    have eprod := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr original.le :
      ((⌈sqrt (mainDegree N:ℝ)⌉₊*timeBits N:ℕ):ℝ)≤e) lp.le
    rw [Nat.cast_mul,mul_assoc] at eprod
    change (⌈sqrt (mainDegree N:ℝ)⌉₊:ℝ)*T≤E e at eprod
    have cross := mul_nonneg ap.le hp.le
    nlinarith only [prod,eprod,cross]
  · have jpos : 0<N.size.size := Nat.size_pos.mpr (Nat.size_pos.mpr np)
    have less : topBits N<e*N.size.size := (Nat.div_lt_iff_lt_mul jpos).mp ((le_max_right _ _).trans_lt shortened)
    have pay := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr less.le : (topBits N:ℝ)≤((e*N.size.size:ℕ):ℝ)) lp.le
    rw [Nat.cast_mul] at pay
    have pay' : (topBits N:ℝ)*log 2≤E e*(N.size.size:ℝ) := by unfold E; nlinarith only [pay]
    have e0 : 0≤E e := mul_nonneg (Nat.cast_nonneg _) lp.le
    have P := mul_le_mul_of_nonneg_left bits e0
    have budget : (3/5:ℝ)*W N≤E e*(7*lam N) := main.1.trans (pay'.trans P)
    rw [pow_one] at poly
    have expCap := log_le_log (mul_pos (by norm_num) g) (show 2*D N≤8*D N by linarith only [g])
    change L N≤TiltedPrimeBand.L (D N) at expCap
    have lcost : 12*lam N≤a := by linarith only [geo.2.2.1,expCap,poly]
    have p := mul_le_mul_of_nonneg_right lcost (mul_nonneg ap.le hp.le)
    change (12*lam N)*(a*H N)≤a*(a*H N) at p
    have id : a*(a*H N)=W N := by rw [←mul_assoc,←pow_two,eq];rfl
    rw [id] at p
    have comp : (a*H N/2)*(7*lam N)≤E e*(7*lam N) := by nlinarith only [p,budget,mul_nonneg ap.le hp.le,geo.2.1]
    exact le_of_mul_le_mul_right comp (by linarith only [geo.2.1])

structure Ranges (N e : ℕ) : Prop where
  muchLarger : 3000*H N≤E e
  bounded : E e≤W N
  smoothLow : (2/5:ℝ)*E e≤log (nextCutoff N e:ℝ)
  smoothHigh : log (nextCutoff N e:ℝ)≤(21/50:ℝ)*E e
  widthLow : E e/2≤log (width N e:ℝ)
  widthHigh : log (width N e:ℝ)≤(3/5:ℝ)*E e
  childWidth : width N e≤childV N
  rationalBelow : FifthOwnRationalPopulation.rationalCutoff N<nextCutoff N e

theorem highRanges : ∀ᶠ N : ℕ in atTop,∀e : ℕ,high N e → e≤firstBits N → Ranges N e := by
  have ev := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp Dtop
  have tRange := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [highLower,actualRanges,FifthOwnRationalPopulation.mainRanges,geometry,tRange,
    ev.eventually_ge_atTop 6000,eventually_gt_atTop (0:ℕ)] with N lower first main geo tRange large np
  intro e active ele
  let T := (timeBits N:ℝ)*log 2
  let B := (baseBits N:ℝ)*log 2
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l2u : log 2≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have H1 : 1≤H N := one_le_mul_of_one_le_of_one_le (one_le_rpow geo.1 (by norm_num)) geo.2.1
  have H0 := zero_le_one.trans H1
  have tp : 0<timeBits N := Nat.mul_pos ((by decide : 0<3).trans_le (ActualFieldDegree.rounding _).2.1)
    (Nat.size_pos.mpr (Nat.size_pos.mpr np))
  have T0 : 0≤T := mul_nonneg (Nat.cast_nonneg _) l2.le
  have TU : T≤H N := by
    have a : T/H N<1 := by simpa only [T,timeBits,Nat.cast_mul,mainDegree] using tRange
    simpa only [one_mul] using ((div_lt_iff₀ (zero_lt_one.trans_le H1)).mp a).le
  have B0 : 0≤B := mul_nonneg (Nat.cast_nonneg _) l2.le
  have BU : B≤3*H N := by
    have a := mul_le_mul_of_nonneg_right (ShortDescent.baseRange N tp).2 l2.le
    have b : B≤3*T := by dsimp only [B,T] at *; nlinarith only [a]
    linarith only [b,TU]
  have EB : 3000*H N≤E e := by
    have x := lower e active
    have l := mul_le_mul_of_nonneg_right (show (6000:ℝ)≤(D N)^(1/6:ℝ) from large) H0
    linarith only [x,l]
  have E0 : 0≤E e := by linarith only [EB,H1]
  have Ei : E e≤W N := by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ele) l2.le).trans first.firstHigh
  let u := ((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/(61/50)
  have I0 : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have I3 : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
  have u0 : 0≤u := by
    dsimp only [u]
    exact div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg I0 (Nat.cast_nonneg _))) (by norm_num)
  have shift : u*log 2=((5001/10000:ℝ)*E e+(5099/10000:ℝ)*B+FifthWindowCase.interior*T)/(61/50) := by
    dsimp only [u,E,B,T];ring
  have yEq : log (nextCutoff N e:ℝ)=max B ((⌈u⌉₊:ℝ)*log 2) := by
    dsimp only [nextCutoff,nextBits,ShortDescent.proposed,B,u]
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_max,max_mul_of_nonneg _ _ l2.le]
  have yl : (2/5:ℝ)*E e≤log (nextCutoff N e:ℝ) := by
    rw [yEq]
    have a := mul_le_mul_of_nonneg_right (Nat.le_ceil u) l2.le
    have p := mul_nonneg I0 T0
    exact (by linarith only [a,p,shift,E0,B0] : (2/5:ℝ)*E e≤(⌈u⌉₊:ℝ)*log 2).trans (le_max_right _ _)
  have yu : log (nextCutoff N e:ℝ)≤(21/50:ℝ)*E e := by
    rw [yEq]
    apply max_le
    · linarith only [BU,EB,H1]
    · have p := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one u0).le l2.le
      have b := mul_le_mul_of_nonneg_right I3 T0
      linarith only [p,add_mul u 1 (log 2),one_mul (log 2),shift,b,TU,BU,l2u,EB,H1]
  have vEq : log (width N e:ℝ)=(boxBits e (baseBits N):ℝ)*log 2 := by simp [width,log_pow]
  have vl : E e/2≤log (width N e:ℝ) := by
    have p := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (widthMargin e (baseBits N)) : ((5001*e:ℕ):ℝ)≤(10000*boxBits e (baseBits N):ℕ)) l2.le
    rw [vEq]
    push_cast at p
    dsimp only [E] at *
    nlinarith only [p,E0]
  have vu : log (width N e:ℝ)≤(3/5:ℝ)*E e := by
    have a : 10000*boxBits e (baseBits N)≤5001*e+5099*baseBits N+9999 := by
      unfold boxBits
      exact (mul_comm _ _).trans_le (Nat.div_mul_le_self _ _)
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a :
      ((10000*boxBits e (baseBits N):ℕ):ℝ)≤(5001*e+5099*baseBits N+9999:ℕ)) l2.le
    rw [vEq]
    push_cast at b
    change (10000*(boxBits e (baseBits N):ℝ))*log 2≤_ at b
    dsimp only [E,B] at *
    nlinarith only [b,BU,EB,H1,l2u]
  have wmono : boxBits e (baseBits N)≤boxBits (firstBits N) (baseBits N) := by
    unfold boxBits
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ele) _) _)
  have yP : 0<(nextCutoff N e:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rP : 0<(FifthOwnRationalPopulation.rationalCutoff N:ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have rc : log (FifthOwnRationalPopulation.rationalCutoff N:ℝ)≤1100*H N := main.2.2.2.2.2.2.2
  have rb := (log_lt_log_iff rP yP).mp (by linarith only [yl,EB,rc,H1])
  exact ⟨EB,Ei,yl,yu,vl,vu,Nat.pow_le_pow_right (by decide : 0<2) wmono,by exact_mod_cast rb⟩

end FifthHighBoxes
