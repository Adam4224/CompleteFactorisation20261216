module

public import LateInternalChargedWork
public import LateMainSourceSearchCode
import all LateInternalGatePrices

@[expose] public section

/-! Astra 6.2. The two level-zero source routes need the sharp log-log
scale of the first child. The native cutoff exponent is charged with
this scale before applying the exact elliptic scanner price. -/

noncomputable section
namespace LateMainSourceGateCost
open Filter Real IntegerInputScales FifthWindowCase
open FifthOwnRationalPopulation (rootScale workScale workTop timeTop)
open FifthHighBoxes (E)
open NativeLateMainSchedule LateInternalGeometry LateInternalProfile
open MainRoutedSchedule (route)
open GuardedCantorRecognition (cutoffBits cutoffBitsExact)
open LateInternalGatePrices (elliptic)
open private ellipticLog from LateInternalGatePrices
open scoped Topology
set_option maxRecDepth 23000
set_option maxHeartbeats 10200000

private theorem logWork {N : ℕ} (d : 0<D N) (l : 0<lam N) (n : 1<N) :
    log (workScale N)=(2/3:ℝ)*lam N+(1/3:ℝ)*log (lam N) := by
  have r : 0<rootScale N := rpow_pos_of_pos d _
  have w : workScale N=rootScale N*rootScale N*lam N := by
    change rootScale N*(rootScale N*lam N)=_
    ring
  rw [w,log_mul (mul_ne_zero r.ne' r.ne') l.ne',log_mul r.ne' r.ne']
  have rd : log (rootScale N)=(1/3:ℝ)*(lam N-log (lam N)) := by
    unfold rootScale D
    rw [log_rpow (div_pos (log_pos (Nat.one_lt_cast.mpr n)) l),log_div (log_pos (Nat.one_lt_cast.mpr n)).ne' l.ne']
    rfl
  rw [rd]
  ring

private theorem secondBudget :
    ∀ᶠ N : ℕ in atTop,∀e : ℕ,E e≤(2855/10000:ℝ)*workScale N →
      E ((2^e:ℕ).size.size)≤(667/1000:ℝ)*lam N := by
  let K : ℝ := log 2-log (log 2)-log (1/2000:ℝ)/3
  filter_upwards [geometry,eventually_gt_atTop (1:ℕ),lamTop.eventually_ge_atTop (6000*max K 0),
    workTop.eventually_ge_atTop (2*log 2)] with N g n reserve work
  have lp : 0<lam N := zero_lt_one.trans_le g.2.1
  have log2 := log_pos (by norm_num : (1:ℝ)<2)
  have wp : 0<workScale N := (mul_pos (by norm_num : (0:ℝ)<2) log2).trans_le work
  have base := logWork (zero_lt_one.trans_le g.1) lp n
  intro e cap
  have ez : 0<(e+1:ℕ) := Nat.succ_pos _
  have s : E (e+1)≤workScale N := by
    unfold E at cap ⊢
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [work,cap,wp.le]
  have line : log ((e+1:ℕ):ℝ)≤log (workScale N)-log (log 2) := by
    have z := log_le_log (Nat.cast_pos.mpr ez) ((le_div_iff₀ log2).mpr s)
    rwa [log_div wp.ne' log2.ne'] at z
  have a := InputDegreeScale.disparity (e+1) ez
  have small := log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ)<1/2000) lp)
  rw [log_mul (by norm_num : (1/2000:ℝ)≠0) lp.ne'] at small
  have keep : 6000*K≤lam N := (mul_le_mul_of_nonneg_left (le_max_left K 0) (by norm_num)).trans reserve
  rw [Nat.size_pow]
  change ((e+1).size:ℝ)*log 2≤_
  change 6000*(log 2-log (log 2)-log (1/2000:ℝ)/3)≤lam N at keep
  linarith only [a.2,line,base,small,keep]

theorem cutoff {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀i : Fin 5,
      E (cutoffBits (childCeiling k N i))≤(437/1000:ℝ)*H N := by
  have t := NativeLateMainLimits.actualLevel late (by decide : 1≤5)
  have limit : MainRoutedSchedule.slope^1*(250/359:ℝ)<2855/10000 := by norm_num [MainRoutedSchedule.slope]
  filter_upwards [t.eventually (gt_mem_nhds limit),secondBudget,LateInternalDepths.all late,
    reserveReady late,workTop.eventually_ge_atTop (10000*log 2),timeTop.eventually_ge_atTop (2000*log 2),
    workTop.eventually_gt_atTop 0,timeTop.eventually_gt_atTop 0] with N hi sec depth ready wr hr wp Hp
  have mono (j : ℕ) : levelBits k N (j+1)≤levelBits k N 1 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      exact (stepDrop late ready.1 (depth j).1 ready.2.1).2.1.trans ih
  intro i
  let e:=levelBits k N (route i+1)
  have v : E e≤(2855/10000:ℝ)*workScale N :=
    (Emono (mono (route i))).trans ((div_lt_iff₀ wp).mp hi).le
  have log2 : 0≤log (2:ℝ) := log_nonneg (by norm_num)
  have wround : log 2≤workScale N/10000 := by
    linarith only [wr]
  have hround : log 2≤H N/2000 := by
    linarith only [hr]
  have first : E ((2^e:ℕ).size)≤(2856/10000:ℝ)*workScale N := by
    rw [Nat.size_pow]
    unfold E at v ⊢
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [v,wround]
  let P:=(((2^e:ℕ).size:ℝ)*((2^e:ℕ).size.size:ℝ))
  have P0 : 0≤P := by dsimp only [P]; positivity
  have id : workScale N*lam N=(H N)^2 := by
    change (rootScale N*(rootScale N*lam N))*lam N=(rootScale N*lam N)^2
    ring
  have core := mul_le_mul first (sec e v) (mul_nonneg (Nat.cast_nonneg _) log2)
    (mul_nonneg (by norm_num : (0:ℝ)≤2856/10000) wp.le)
  have sq : (sqrt P*log 2)^2≤((4365/10000:ℝ)*H N)^2 := calc
    _ = E ((2^e:ℕ).size)*E ((2^e:ℕ).size.size) := by
      unfold E
      rw [mul_pow,sq_sqrt P0]
      dsimp only [P]
      ring
    _ ≤ ((2856/10000:ℝ)*workScale N)*((667/1000:ℝ)*lam N) := core
    _ = ((2856/10000:ℝ)*(667/1000))*(H N)^2 := by rw [←id];ring
    _ ≤ ((4365/10000:ℝ)^2)*(H N)^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm
  have radius : sqrt P*log 2≤(4365/10000:ℝ)*H N := by
    simpa only [abs_of_nonneg (mul_nonneg (sqrt_nonneg _) log2),
      abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4365/10000) Hp.le)] using (sq_le_sq.mp sq)
  have ceiling : (cutoffBits (2^e):ℝ)≤sqrt P+1 := by
    rw [cutoffBitsExact,Nat.cast_mul]
    exact (Nat.ceil_lt_add_one (sqrt_nonneg P)).le
  change E (cutoffBits (2^e))≤_
  exact (mul_le_mul_of_nonneg_right ceiling log2).trans (by
    rw [add_mul,one_mul]
    linarith only [radius,hround])

theorem scanner {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,∀i : Fin 5,
      (elliptic (childCeiling k N i):ℝ)≤exp ((619/1000:ℝ)*H N) := by
  filter_upwards [cutoff late,timeTop.eventually_ge_atTop (10000*log 2),timeTop.eventually_gt_atTop 0]
    with N cut rnd hp
  intro i
  apply (log_le_log_iff (by unfold elliptic; positivity) (exp_pos _)).mp
  rw [log_exp]
  have used := mul_le_mul_of_nonneg_left (cut i) (by norm_num : (0:ℝ)≤1415/1000)
  linarith only [ellipticLog (childCeiling k N i),used,rnd,hp]

end LateMainSourceGateCost
set_option linter.hashCommand false in
#print axioms LateMainSourceGateCost.scanner
