module

public import NativePrimeClockRate
public import IntegerInputScales

@[expose] public section

/-! Astra 6.2. The search-node multiplier at the actual binary fuel
has zero leading exponent on the manuscript's scale. -/
noncomputable section
namespace LateInternalOverhead

open Filter Real IntegerInputScales
open FifthOwnRationalPopulation (timeTop)
open scoped Topology
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def multiplier (N : ℕ) : ℕ := (1024*(N.size+1)^2)^N.size.size

theorem multiplierRate (η : ℝ) (ηp : 0<η) :
    ∀ᶠ N : ℕ in atTop,(multiplier N:ℝ)≤exp (η*H N) := by
  filter_upwards [InputDegreeScale.secondBits.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    InputDegreeScale.secondLog.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    IntegerInputScales.schedule 0,geometry,InputDegreeScale.sizeTop.eventually_ge_atTop 1,
    Ltop.eventually_ge_atTop (256/η)] with N double logN hi g sz ext
  have l1 : 1≤lam N := g.2.1
  have l0 := zero_lt_one.trans_le l1
  have L1 : 1≤L N := (by norm_num : (1:ℝ)≤16).trans hi.2.1
  have logs : log (N.size:ℝ)<2*lam N := (div_lt_iff₀ l0).mp logN
  have log2Lo : (1/2:ℝ)≤log 2 := Real.log_two_gt_d9.le.trans' (by norm_num)
  have log2Up : log 2≤1 := by simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have depth : (N.size.size:ℝ)≤4*lam N := by
    have t := mul_le_mul_of_nonneg_left log2Lo (Nat.cast_nonneg N.size.size)
    linarith only [t,(div_lt_iff₀ l0).mp double]
  have pos : 0<(N.size:ℝ) := Nat.cast_pos.mpr sz
  have lens : log ((N.size:ℝ)+1)≤3*lam N := by
    have p := log_le_log (by positivity : (0:ℝ)<(N.size:ℝ)+1)
      (by have h : (1:ℝ)≤N.size := Nat.one_le_cast.mpr sz;linarith only [h] : (N.size:ℝ)+1≤2*N.size)
    rw [log_mul (by norm_num) pos.ne'] at p
    linarith only [p,logs,log2Up,l1]
  have logC : log (1024:ℝ)≤10 := by
    rw [show (1024:ℝ)=2^10 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log2Up]
  have upper : (N.size.size:ℝ)*(log 1024+2*log ((N.size:ℝ)+1))≤256*(L N)^2 := by
    have bound : log (1024:ℝ)+2*log ((N.size:ℝ)+1)≤16*lam N :=
      by linarith only [logC,lens,l1]
    have p := mul_le_mul depth bound
      (add_nonneg (log_nonneg (by norm_num)) (mul_nonneg (by norm_num) (log_nonneg (by have a : (0:ℝ)≤N.size := Nat.cast_nonneg _; linarith only [a])))) (by positivity : 0≤4*lam N)
    have q := pow_le_pow_left₀ l0.le g.2.2.1 2
    nlinarith only [p,q]
  have reserve : 256≤η*L N := (div_le_iff₀ ηp).mp ext |>.trans_eq (mul_comm _ _)
  have hp : (L N)^3≤H N := calc
    _ ≤ (L N)^3*(L N)^13 :=
      le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans L1) _) (one_le_pow₀ (n := 13) L1)
    _ = (L N)^16 := by rw [←pow_add]
    _ ≤ H N := hi.2.2.2.2.2.2.1
  have debit : 256*(L N)^2≤η*H N := calc
    _ ≤ (η*L N)*(L N)^2 := mul_le_mul_of_nonneg_right reserve (sq_nonneg _)
    _ = η*(L N)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp ηp.le
  apply (log_le_log_iff (by unfold multiplier;positivity) (exp_pos _)).mp
  rw [log_exp]
  unfold multiplier
  push_cast
  rw [log_pow,log_mul (by norm_num) (pow_ne_zero _ (by positivity)),log_pow]
  norm_num only [Nat.cast_ofNat]
  exact upper.trans debit

theorem polynomial (η C : ℝ) (ηp : 0<η) (Cp : 0<C) (powers : ℕ) :
    ∀ᶠ N : ℕ in atTop,C*((N.size:ℝ)+1)^powers≤exp (η*H N) := by
  filter_upwards [(NativePrimeClockRate.polynomial C Cp powers).eventually (gt_mem_nhds ηp),
    timeTop.eventually_gt_atTop 0] with N ratio hp
  exact (log_le_log_iff (by positivity) (exp_pos _)).mp
    (by rw [log_exp];exact ((div_lt_iff₀ hp).mp ratio).le)

end LateInternalOverhead
set_option linter.hashCommand false in
#print axioms LateInternalOverhead.multiplierRate
