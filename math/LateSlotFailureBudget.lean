module

public import LatePrivateCutoffs
public import PrivateRawFailureBudget
public import LateAuxiliaryPoolBudget

@[expose] public section

/-! Astra 6.2. Sum the numerical and recursive failures over every corrected raw private address. -/
noncomputable section
namespace LateSlotFailureBudget
open Filter Real IntegerInputScales FifthOwnRationalPopulation
open LatePrivateCutoffs (raw)
open LateAuxiliarySchedule (base reserve)
open LateAuxiliaryPoolBudget (upper)
open scoped Topology
set_option maxHeartbeats 2400000

private theorem tiny (n : ℕ) (large : 16≤n) :
    (20*(n:ℝ))/(2:ℝ)^(128*n)+1/(16*(2:ℝ)^n)≤2/(2:ℝ)^n := by
  have little (i : ℕ) : i<2^i := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have a := (little n).le
  have b := Nat.pow_le_pow_right (by decide : 0<2) (show n+5≤127*n by omega)
  rw [pow_add] at b
  have pc : 20*n≤2^(127*n) := by nlinarith only [Nat.mul_le_mul_left 20 a,b,show (2:ℕ)^5=32 by decide]
  have cast : 20*(n:ℝ)≤(2:ℝ)^(127*n) := by exact_mod_cast pc
  have den : (0:ℝ)<2^n := by positivity
  have hi : (20*(n:ℝ))/(2:ℝ)^(128*n)≤1/(2:ℝ)^n := by
    rw [div_le_div_iff₀ (by positivity) den,one_mul,show 128*n=127*n+n by omega,pow_add]
    exact mul_le_mul_of_nonneg_right cast den.le
  have lo : 1/(16*(2:ℝ)^n)≤1/(2:ℝ)^n := one_div_le_one_div_of_le den (by linarith only [den])
  linarith only [hi,lo,show 1/(2:ℝ)^n+1/(2:ℝ)^n=2/(2:ℝ)^n by ring]

theorem affordable {k : ℕ} (late : 15≤k) :
    ∀ᶠ N : ℕ in atTop,(raw k N:ℝ)*PrivateOriginalRows.failureBudget N≤exp (-H N) := by
  have b := (LateAuxiliarySchedule.baseRange ((by decide : 12≤15).trans late)).2
  have e : LateAuxiliarySchedule.epsilon k≤1 := by
    unfold LateAuxiliarySchedule.epsilon
    have den : (1:ℝ)≤(2^k:ℕ) := Nat.one_le_cast.mpr (Nat.one_le_two_pow)
    exact (one_div_le_one_div_of_le zero_lt_one den).trans_eq (by norm_num)
  have ep : 0≤LateAuxiliarySchedule.epsilon k := by unfold LateAuxiliarySchedule.epsilon; positivity
  have z : reserve k≤1 := by simpa only [LateAuxiliarySchedule.reserve,pow_two,one_mul] using mul_le_mul e e ep zero_le_one
  have rp := (LatePrivateCutoffs.raw_limit late).eventually
    (gt_mem_nhds (by linarith only [b,z] : base k+reserve k/4+1077/1375<3))
  have big := (AuxiliaryPrintedScales.alphabetScale LateAuxiliarySchedule.mainD 1024
    (by norm_num [LateAuxiliarySchedule.mainD]) (by norm_num)).eventually (lt_mem_nhds (by norm_num : (4:ℝ)<1024))
  filter_upwards [rp,big,timeTop.eventually_ge_atTop 1,InputDegreeScale.sizeTop.eventually_ge_atTop 16,
    LateAuxiliaryPoolBudget.both] with N rp bp H1 size tail
  have hp : 0<H N := zero_lt_one.trans_le H1
  have tip : 0<(raw k N:ℝ) := Nat.cast_pos.mpr (LatePrivateCutoffs.raw_pos _ _)
  have up : 0<(upper N:ℝ) := by unfold upper AuxiliaryPrintedScales.alphabet; positivity
  have bound : (raw k N:ℝ)*2≤upper N := by
    apply (log_le_log_iff (mul_pos tip (by norm_num)) up).mp
    rw [log_mul tip.ne' (by norm_num)]
    have l := (div_lt_iff₀ hp).mp rp
    have h := (lt_div_iff₀ hp).mp bp
    linarith only [l,h,H1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have small := tiny N.size size
  have price := mul_le_mul_of_nonneg_left small tip.le
  calc
    _ ≤ (raw k N:ℝ)*(2/(2:ℝ)^N.size) := price
    _ = ((raw k N:ℝ)*2)/(2:ℝ)^N.size := (mul_div_assoc _ _ _).symm
    _ ≤ (upper N:ℝ)/(2:ℝ)^N.size := div_le_div_of_nonneg_right bound (by positivity)
    _ ≤ exp (-H N) := by simpa only [one_div,one_mul,inv_pow,div_eq_mul_inv] using tail.1

end LateSlotFailureBudget
set_option linter.hashCommand false in
#print axioms LateSlotFailureBudget.affordable
