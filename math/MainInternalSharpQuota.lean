module

public import MainInternalPhysicalEndpoint
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Cancellation of the integer field and width overhead by the printed interior reserve. -/
noncomputable section
namespace MainInternalSharpQuota
open Filter Real IntegerInputScales FifthWindowCase FifthIncomingNormalization
open FifthOwnRationalPopulation (rootScale workScale mainRanges scaleTop workTop timeTop rootIdentity)
open MainInternalRational
open scoped Classical Topology
set_option maxRecDepth 7000
set_option maxHeartbeats 1400000

structure Bounds (N : ℕ) : Prop where
  degreeLow : (8299999999999/10000000000000:ℝ)*rootScale N≤mainDegree N
  degreeHigh : (8300000000001/10000000000000:ℝ)*(rootScale N)≥mainDegree N
  timeLow : (8299999999999/10000000000000:ℝ)*H N≤(timeBits N:ℝ)*log 2
  top : (topBits N:ℝ)*log 2≤(87047353761/125000000000:ℝ)*workScale N
  width : log (parentV N:ℝ)≤(34825905293/100000000000:ℝ)*workScale N
  height : log (M N:ℝ)≤(1204819277111/1000000000000:ℝ)*workScale N
  interiorCost : (950668691821/500000000000:ℝ)*workScale N≤(mainDegree N:ℝ)*FifthWindowCase.interior*((timeBits N:ℝ)*log 2)
  overhead : log 8+21*log (N.size:ℝ)+log (mainDegree N:ℝ)+(mainDegree N:ℝ)*log 2≤(1/100000000000:ℝ)*workScale N

theorem bounds : ∀ᶠ N : ℕ in atTop,Bounds N := by
  have deg := ActualFieldDegree.scale (by norm_num : (0:ℝ)<83/100)
  have dL := deg.1.eventually (lt_mem_nhds (by norm_num : (8299999999999/10000000000000:ℝ)<83/100))
  have dU := deg.1.eventually (gt_mem_nhds (by norm_num : (83/100:ℝ)<8300000000001/10000000000000))
  have tL := deg.2.eventually (lt_mem_nhds (by norm_num : (8299999999999/10000000000000:ℝ)<83/100))
  have tU := deg.2.eventually (gt_mem_nhds (by norm_num : (83/100:ℝ)<84/100))
  filter_upwards [IntegerInputScales.geometry,dL,dU,tL,tU,scaleTop.eventually_ge_atTop 10000000000000000,
    timeTop.eventually_ge_atTop 10000000000000000,lamTop.eventually_ge_atTop 10000000000000000,eventually_gt_atTop (0:ℕ),
    mainRanges] with N geo dl du tl tu xbig Hbig lbig np main
  let x := rootScale N
  let W := workScale N
  let d : ℝ := mainDegree N
  let e : ℝ := topBits N
  let k : ℝ := kTop N
  let t : ℝ := (timeBits N:ℝ)*log 2
  have xp : 0<x := by linarith only [xbig]
  have Hp : 0<H N := by linarith only [Hbig]
  have wp : 0<W := mul_pos xp Hp
  have nl : x*W=log (N:ℝ) := rootIdentity geo.1 geo.2.1
  have l0 := log_pos (by norm_num : (1:ℝ)<2)
  have l1 : log 2≤1 := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans_eq (by norm_num)
  have dlow : (8299999999999/10000000000000:ℝ)*x≤d := ((lt_div_iff₀ xp).mp dl).le
  have dhigh : d≤(8300000000001/10000000000000:ℝ)*x := ((div_lt_iff₀ xp).mp du).le
  have dp : 0<d := (mul_pos (by norm_num) xp).trans_le dlow
  have ll : (8299999999999/10000000000000:ℝ)*H N≤t := by
    have h : (8299999999999/10000000000000:ℝ)<t/H N := by simpa only [t,timeBits,mainDegree,Nat.cast_mul] using tl
    exact ((lt_div_iff₀ Hp).mp h).le
  have uu : t≤(84/100:ℝ)*H N := by
    have h : t/H N<(84/100:ℝ) := by simpa only [t,timeBits,mainDegree,Nat.cast_mul] using tu
    exact ((div_lt_iff₀ Hp).mp h).le
  have kL : (358999999999/500000000000:ℝ)*x≤k := by
    have l : 359*mainDegree N≤415*kTop N := by unfold kTop;omega
    have z : (359:ℝ)*d≤415*k := by dsimp only [d,k];exact_mod_cast l
    linarith only [z,dlow,xp]
  have bits : 2*kTop N*topBits N≤N.size := calc
    _ ≤ 2*kTop N*((N.size-5)/(2*kTop N)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ N.size-5 := by simpa only [mul_comm] using Nat.div_mul_le_self (N.size-5) (2*kTop N)
    _ ≤ _ := Nat.sub_le _ _
  have eq : 2*k*e≤(N.size:ℝ) := by dsimp only [k,e];exact_mod_cast bits
  have pow := InputDegreeScale.disparity N np
  have pay := mul_le_mul_of_nonneg_right eq l0.le
  have t0 : 0≤2*(e*log 2) := mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) l0.le)
  have lm := mul_le_mul_of_nonneg_right kL t0
  have bigw : 10000000000000000*x≤x*W := by
    have z := mul_le_mul_of_nonneg_left Hbig xp.le
    change x*10000000000000000≤W at z
    simpa only [mul_comm x (10000000000000000:ℝ)] using mul_le_mul_of_nonneg_left (by linarith only [z,xbig] : (10000000000000000:ℝ)≤W) xp.le
  have etop : e*log 2≤(87047353761/125000000000:ℝ)*W := by
    apply (mul_le_mul_iff_right₀ xp).mp
    nlinarith only [nl,pow.2,pay,lm,bigw,xbig,l1]
  have upBase := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (show 0≤(9614997/10000000:ℝ)*timeBits N/(83/100) by positivity)).le l0.le
  change (baseBits N:ℝ)*log 2≤_ at upBase
  have base1 : (baseBits N:ℝ)*log 2≤2*H N := by
    dsimp only [t] at uu
    linarith only [upBase,uu,l1,Hbig]
  have vr : 10000*boxBits (topBits N) (baseBits N)≤5001*topBits N+5099*baseBits N+10000 := by unfold boxBits;omega
  have vw := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr vr : ((10000*boxBits (topBits N) (baseBits N):ℕ):ℝ)≤
    ((5001*topBits N+5099*baseBits N+10000:ℕ):ℝ)) l0.le
  push_cast at vw
  have wH : 10000000000000000*H N≤W := mul_le_mul_of_nonneg_right xbig Hp.le
  have width : log (parentV N:ℝ)≤(34825905293/100000000000:ℝ)*W := by
    simp only [parentV,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    change (topBits N:ℝ)*log 2≤_ at etop
    nlinarith only [vw,etop,base1,wH,l1,Hbig]
  have mp : 0<(M N:ℝ) := by
    by_contra! no
    have eq : (M N:ℝ)=0 := le_antisymm no (Nat.cast_nonneg _)
    have a := main.2.2.2.2.1
    change W≤log (M N:ℝ) at a
    rw [eq,log_zero] at a
    exact (not_le_of_gt wp) a
  have hM : log (M N:ℝ)≤(1204819277111/1000000000000:ℝ)*W := by
    have p : 0<(N:ℝ) := Nat.cast_pos.mpr np
    have bound : (M N:ℝ)≤(N:ℝ)^(1/d) := Nat.floor_le (rpow_nonneg p.le _)
    have z := log_le_log mp bound
    rw [log_rpow p,one_div_mul_eq_div] at z
    apply z.trans ((div_le_iff₀ dp).mpr ?_)
    have low := mul_le_mul_of_nonneg_right dlow wp.le
    nlinarith only [nl,low,mul_pos xp wp]
  have interiorLower : (2759961363979/1000000000000:ℝ)≤FifthWindowCase.interior := by norm_num [FifthWindowCase.interior]
  have it := mul_le_mul dlow ll (mul_nonneg (by norm_num : (0:ℝ)≤8299999999999/10000000000000) Hp.le) dp.le
  have di := mul_le_mul interiorLower it
    (mul_nonneg (mul_nonneg (by norm_num) xp.le) (mul_nonneg (by norm_num) Hp.le))
    ((by norm_num : (0:ℝ)≤2759961363979/1000000000000).trans interiorLower)
  have intCost : (950668691821/500000000000:ℝ)*W≤d*FifthWindowCase.interior*t := by
    change _*(x*H N)≤_
    nlinarith only [di,mul_pos xp Hp]
  have sn := IntegerInputScales.logSize np
  have nlog : 1≤log (N:ℝ) := by
    have p := mul_le_mul_of_nonneg_left Hbig xp.le
    have p' := mul_le_mul_of_nonneg_left xbig wp.le
    change x*10000000000000000≤W at p
    nlinarith only [nl,p,p',xbig]
  have nsp : 0<(N.size:ℝ) := Nat.cast_pos.mpr (Nat.size_pos.mpr np)
  have lsize := log_le_log nsp (by linarith only [sn,nlog] : (N.size:ℝ)≤3*log (N:ℝ))
  rw [log_mul (by norm_num) (zero_lt_one.trans_le nlog).ne'] at lsize
  change log (N.size:ℝ)≤log 3+lam N at lsize
  have lx := mul_le_mul_of_nonneg_right xbig (zero_le_one.trans geo.2.1)
  change 10000000000000000*lam N≤H N at lx
  have wx : 10000000000000000*x≤W := by
    change 10000000000000000*x≤x*H N
    rw [mul_comm (10000000000000000:ℝ)]
    exact mul_le_mul_of_nonneg_left Hbig xp.le
  have dl := mul_le_mul_of_nonneg_left l1 dp.le
  refine ⟨dlow,dhigh,ll,etop,width,hM,intCost,?_⟩
  change log 8+21*log (N.size:ℝ)+log d+d*log 2≤_
  linarith only [lsize,lx,wH,wx,dl,dhigh,log_le_sub_one_of_pos dp,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),lbig]

theorem paid : ∀ᶠ N : ℕ in atTop,
    log 8+21*log (N.size:ℝ)+log (mainDegree N:ℝ)+(mainDegree N:ℝ)*log 2+
      2*log (parentV N:ℝ)+log (M N:ℝ)≤
      (mainDegree N:ℝ)*FifthWindowCase.interior*((timeBits N:ℝ)*log 2) := by
  filter_upwards [bounds,workTop.eventually_ge_atTop 0] with N b wp
  linarith only [b.overhead,b.width,b.height,b.interiorCost,wp]

end MainInternalSharpQuota
#print axioms MainInternalSharpQuota.paid
