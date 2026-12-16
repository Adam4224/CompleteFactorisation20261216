module

public import PhysicalAcceptedMoments
public import FifthChildAlgebra
public import MainRoutedPoolPrices

@[expose] public section

/-! Astra 6.2. The largest simultaneous root index in the main-field
transfer is at most Y₁²Y₂. Both rounded high steps leave a positive
work-scale gap between this index and the native Gaussian width. -/
noncomputable section
namespace PhysicalRootIndexRoom
open Filter Real FifthWindowCase FifthOwnRationalPopulation IntegerInputScales
open scoped Classical Topology
set_option maxHeartbeats 2500000
def cap (N : ℕ) := (childY N)^2*FifthChildAlgebra.cutoff N

private theorem next (N e : ℕ) (θ : ℝ) (θlo : 61/50≤θ)
    (H1 : 1≤H N) (time : (timeBits N:ℝ)*log 2≤H N) (base : (baseBits N:ℝ)*log 2≤2*H N) :
    ((ShortDescent.proposed N e θ:ℕ):ℝ)*log 2≤(411/1000:ℝ)*((e:ℝ)*log 2)+6*H N := by
  let u:=((5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N)/θ
  have l0 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have l1 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have t0 : 0≤(timeBits N:ℝ)*log 2:=mul_nonneg (Nat.cast_nonneg _) l0
  have e0 : 0≤(e:ℝ)*log 2:=mul_nonneg (Nat.cast_nonneg _) l0
  have ip : 0≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have im : FifthWindowCase.interior≤3 := by norm_num [FifthWindowCase.interior]
  have θp : 0<θ := (by norm_num : (0:ℝ)<61/50).trans_le θlo
  have numerator : 0≤(5001/10000:ℝ)*e+(5099/10000:ℝ)*baseBits N+FifthWindowCase.interior*timeBits N := by positivity
  have ceil := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg numerator θp.le)).le l0
  have den:=mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left numerator (by norm_num : (0:ℝ)<61/50) θlo) l0
  have ic:=mul_le_mul_of_nonneg_right im t0
  change ((max (baseBits N) ⌈u⌉₊:ℕ):ℝ)*log 2≤_
  rw [Nat.cast_max,max_mul_of_nonneg _ _ l0]
  apply max_le
  · linarith only [base,H1,e0]
  · dsimp only [u]
    linarith only [ceil,den,ic,e0,base,time,H1,l1]

theorem ranges : ∀ᶠ N : ℕ in atTop,
    log (cap N:ℝ)+workScale N/200≤log (ShortScorePhysicalWidth.sigma N:ℝ) ∧
    log (cap N:ℝ)+workScale N/200≤(topBits N:ℝ)*log 2 := by
  have late := (ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)).2.eventually
    (gt_mem_nhds (by norm_num : (83/100:ℝ)<1))
  filter_upwards [mainRanges,scaleTop.eventually_ge_atTop 100000,timeTop.eventually_ge_atTop 2,
    InputDegreeScale.sizeTop.eventually_ge_atTop 1,late] with N main ratio H1 bits clock
  have hp : 0<H N := by linarith only [H1]
  have t : (timeBits N:ℝ)*log 2≤H N := by
    have low : ((timeBits N:ℝ)*log 2)/H N<1 := by simpa [timeBits,mainDegree] using clock
    simpa only [one_mul] using ((div_lt_iff₀ hp).mp low).le
  have l0 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have l1 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ceil:=mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)).le l0
  change (baseBits N:ℝ)*log 2≤_ at ceil
  have base : (baseBits N:ℝ)*log 2≤2*H N := by linarith only [ceil,t,l1,H1]
  have θlo : 61/50≤thetaTop N := by unfold thetaTop;split <;> norm_num
  have e1:=next N (topBits N) (thetaTop N) θlo (by linarith only [H1]) t base
  change (firstBits N:ℝ)*log 2≤_ at e1
  have e2:=next N (firstBits N) (61/50) le_rfl (by linarith only [H1]) t base
  change (FifthChildAlgebra.secondBits N:ℝ)*log 2≤_ at e2
  have w : (5001:ℝ)*topBits N≤10000*boxBits (topBits N) (baseBits N) := by
    exact_mod_cast widthMargin (topBits N) (baseBits N)
  have width:=mul_le_mul_of_nonneg_right w l0
  have scale : 100000*H N≤workScale N := mul_le_mul_of_nonneg_right ratio hp.le

  have jb := log_nonneg (Nat.one_le_cast.mpr bits : 1≤(N.size:ℝ))
  unfold cap childY FifthChildAlgebra.cutoff ShortScorePhysicalWidth.sigma parentV
  push_cast
  simp only [log_mul (by positivity : (0:ℝ)<((2:ℝ)^firstBits N)^2).ne' (by positivity : (0:ℝ)<(2:ℝ)^FifthChildAlgebra.secondBits N).ne',log_pow]
  constructor
  · rw [log_mul (by positivity) (by positivity)]
    simp only [log_pow]
    norm_num1
    linarith only [e1,e2,width,scale,main.1,jb,H1]
  · norm_num1
    linarith only [e1,e2,scale,main.1,H1]

theorem main : ∀ᶠ N : ℕ in atTop, log (cap N:ℝ)+workScale N/200≤log (ShortScorePhysicalWidth.sigma N:ℝ) :=
  ranges.mono (fun _ info=>info.1)
end PhysicalRootIndexRoom
#print axioms PhysicalRootIndexRoom.main
