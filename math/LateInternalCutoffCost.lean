module

public import LateInternalDepths
public import LateInternalRationalOddsScale
public import LateInternalGuard
public import FastEllipticSchedule
import all LateInternalRationalOddsScale

@[expose] public section

/-! Astra 6.2. The native internal recognizer has a strictly smaller
large cutoff than a top source. Low, rational and preliminary base
recognition all have cutoff square-root logarithm o(H). -/
noncomputable section
namespace LateInternalCutoffCost

open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (workScale workTop timeTop rootScale scaleTop rationalBits rationalCutoff mainRanges)
open FifthIncomingNormalization (y)
open FifthHighBoxes (E)
open NativeLateMainSchedule NativeLateMainIncoming LateInternalGeometry LateInternalProfile
open GuardedCantorRecognition (cutoffBits cutoffBitsExact)
open private thresholdLimit from LateInternalRationalOddsScale
open scoped Topology
set_option maxHeartbeats 7400000
set_option maxRecDepth 23000

theorem dyadic {v l z a t : ℝ} (vl : v<l) (a0 : 0≤a) (lt : l*t≤a^2) (za : a<z) (t1 : 1<t) :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,e+1≤N.size → E e≤v*workScale N →
      E (cutoffBits (2^e))≤z*H N := by
  filter_upwards [workTop.eventually_ge_atTop (log 2/(l-v)),timeTop.eventually_ge_atTop (log 2/(z-a)),
    InputDegreeScale.secondBits.eventually (gt_mem_nhds t1),geometry] with N w h cb g
  intro e fit bound
  have w' : log 2≤(l-v)*workScale N := (div_le_iff₀ (sub_pos.mpr vl)).mp w |>.trans_eq (mul_comm _ _)
  have h' : log 2≤(z-a)*H N := (div_le_iff₀ (sub_pos.mpr za)).mp h |>.trans_eq (mul_comm _ _)
  have lm : 0<lam N := zero_lt_one.trans_le g.2.1
  have Hpos : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans g.1) _) lm.le
  have log2 : 0≤log 2 := log_nonneg (by norm_num)
  have ysize : (2^e:ℕ).size=e+1 := by rw [Nat.size_pow]
  have l1 : (((2^e:ℕ).size:ℝ)*log 2)≤l*workScale N := by
    rw [ysize,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    change E e+log 2≤l*workScale N
    nlinarith only [bound,w']
  have l2 : (((2^e:ℕ).size.size:ℝ)*log 2)≤t*lam N := by
    have d := Nat.size_le_size (ysize.symm ▸ fit)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr d) log2).trans
      ((div_lt_iff₀ lm).mp cb).le
  let P := (((2^e:ℕ).size:ℝ)*((2^e:ℕ).size.size:ℝ))
  have P0 : 0≤P := by dsimp only [P];positivity
  have fact : workScale N*lam N=(H N)^2 := by
    change (rootScale N*(rootScale N*lam N))*lam N=(rootScale N*lam N)^2
    ring
  have first' : 0≤l*workScale N := (mul_nonneg (Nat.cast_nonneg _) log2).trans l1
  have core := mul_le_mul l1 l2 (mul_nonneg (Nat.cast_nonneg _) log2) first'
  have sq : (sqrt P*log 2)^2≤(a*H N)^2 := calc
    _ = (((2^e:ℕ).size:ℝ)*log 2)*(((2^e:ℕ).size.size:ℝ)*log 2) := by rw [mul_pow,sq_sqrt P0];dsimp only [P];ring
    _ ≤ (l*workScale N)*(t*lam N) := core
    _ = (l*t)*(H N)^2 := by rw [←fact];ring
    _ ≤ a^2*(H N)^2 := mul_le_mul_of_nonneg_right lt (sq_nonneg _)
    _ = (a*H N)^2 := (mul_pow _ _ _).symm
  have radius : sqrt P*log 2≤a*H N :=
    by simpa only [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) log2),abs_of_nonneg (mul_nonneg a0 Hpos)] using (sq_le_sq.mp sq)
  have ceiling : (cutoffBits (2^e):ℝ)≤sqrt P+1 := by
    rw [cutoffBitsExact,Nat.cast_mul]
    exact (Nat.ceil_lt_add_one (sqrt_nonneg P)).le
  calc
    E (cutoffBits (2^e)) ≤ (sqrt P+1)*log 2 := mul_le_mul_of_nonneg_right ceiling log2
    _ ≤ z*H N := by rw [add_mul,one_mul];nlinarith only [radius,h']

theorem negligible {η : ℝ} (ηp : 0<η) :
    ∃ v : ℝ,0<v ∧ ∀ᶠ N : ℕ in atTop,∀e : ℕ,e+1≤N.size → E e≤v*workScale N →
      E (cutoffBits (2^e))≤η*H N := by
  let v:=(η/4)^2
  refine ⟨v,sq_pos_of_pos (div_pos ηp (by norm_num)),?_⟩
  exact dyadic (v:=v) (l:=2*v) (z:=η) (a:=η/2) (t:=2)
     (by dsimp only [v];nlinarith only [sq_pos_of_pos (div_pos ηp (by norm_num : (0:ℝ)<4))])
     (half_pos ηp).le (by dsimp only [v];ring_nf;exact le_rfl) (by linarith only [ηp]) (by norm_num)

theorem topPlus {N : ℕ} (hp : 0<N) : topBits N+1≤N.size := by
  unfold topBits
  have b := (Nat.div_le_self (N.size-5) (2*kTop N)).trans (Nat.sub_le _ _)
  have h := Nat.size_pos.mpr hp
  omega

theorem internal {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀j : ℕ, E (cutoffBits (2^cut k N (levelBits k N (j+1))))≤(35/100:ℝ)*H N := by
  have high := NativeLateMainLimits.actualLevel late (by decide : 2≤5)
  have margin : MainRoutedSchedule.slope^2*(250/359:ℝ)<12/100 := by norm_num [MainRoutedSchedule.slope]
  have b := dyadic (v:=12/100) (l:=1201/10000) (a:=348/1000) (z:=35/100) (t:=1001/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [b,high.eventually (gt_mem_nhds margin),LateInternalDepths.all late,
    reserveReady late,workTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with N pay hi depths ready wpos np
  have mono (j : ℕ) : cut k N (levelBits k N (j+1))≤levelBits k N 2 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have step := stepDrop late ready.1 (depths (j+1)).1 ready.2.1
      exact step.2.1.trans ih
  intro j
  let e:=levelBits k N (j+1)
  have cutUp := (stepDrop late ready.1 (depths j).1 ready.2.1).2.1
  have cap : cut k N e+1≤N.size :=
    (Nat.add_le_add_right (cutUp.trans ((depths j).2.trans ready.2.2.2.2.1)) 1).trans (topPlus np)
  exact pay _ cap ((Emono (mono j)).trans ((div_lt_iff₀ wpos).mp hi).le)

theorem small {k : ℕ} (late : 15≤k) (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,(E (cutoffBits (y N))≤η*H N) ∧
      E (cutoffBits (2^lower k N))≤η*H N ∧
      ∀j : ℕ,¬MainInternalRationalOddsScale.high N (levelBits k N (j+1)) →
        E (cutoffBits (2^cut k N (levelBits k N (j+1))))≤η*H N := by
  obtain ⟨v,vp,pay⟩ := negligible ηp
  filter_upwards [pay,thresholdLimit.eventually (gt_mem_nhds vp),
    (NativeLateMainLimits.baseToWork late).eventually (gt_mem_nhds vp),LateInternalGuard.cutoff,
    LateInternalDepths.all late,reserveReady late,scaleTop.eventually_ge_atTop ((1100:ℝ)/v),
    workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0,mainRanges,eventually_gt_atTop (0:ℕ)]
    with N cost th base yUp depth ready big Wpos Hpos main np
  have top := topPlus np
  have ybits : rationalBits N≤topBits N := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp yUp
  have scale : 1100≤v*rootScale N := (div_le_iff₀ vp).mp big |>.trans_eq (mul_comm _ _)
  have ylog : E (rationalBits N)≤v*workScale N := by
    have low : E (rationalBits N)≤1100*H N := by
      simpa only [y,rationalCutoff,Nat.cast_pow,Nat.cast_ofNat,log_pow,E] using main.2.2.2.2.2.2.2
    exact low.trans ((mul_le_mul_of_nonneg_right scale Hpos.le).trans_eq (by unfold workScale;ring))
  refine ⟨cost _ ((Nat.add_le_add_right ybits 1).trans top) ylog,
    cost _ ((Nat.add_le_add_right (ready.2.2.2.1.le.trans ready.2.2.2.2.1) 1).trans top)
      ((div_lt_iff₀ Wpos).mp base).le,?_⟩
  intro j low
  let e := levelBits k N (j+1)
  have hi : e≤threshold N := Nat.le_of_not_gt low
  have cutOff : cut k N e≤e := (stepDrop late ready.1 (depth j).1 ready.2.1).2.1
  exact cost _ ((Nat.add_le_add_right (cutOff.trans ((depth j).2.trans ready.2.2.2.2.1)) 1).trans top)
    ((Emono (cutOff.trans hi)).trans ((div_lt_iff₀ Wpos).mp th).le)

end LateInternalCutoffCost
set_option linter.hashCommand false in
#print axioms LateInternalCutoffCost.internal
set_option linter.hashCommand false in
#print axioms LateInternalCutoffCost.small
