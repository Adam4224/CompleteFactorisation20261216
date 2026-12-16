module

public import LatePrivateCutoffs
public import NativePrimeClockRate
public import FixedProgramDovetail

@[expose] public section

/-! Astra 6.2. Effective time scales used in the uniform recursive
price. Only eventual monotonicity is required when inputs are split. -/
noncomputable section
namespace CompleteScheduleGeometry
open Filter Real IntegerInputScales FixedProgramDovetail
open scoped Topology
set_option maxHeartbeats 1000000

theorem cube {N : ℕ} (g : 1≤D N) (l : 1≤lam N) : (H N)^3=log (N:ℝ)*(lam N)^2 := by
  have c : ((D N)^(1/3:ℝ))^3=D N := by
    rw [←rpow_natCast,←rpow_mul (by linarith : 0≤D N)]
    norm_num
  have nz : lam N≠0 := by linarith
  rw [H,mul_pow,c,D]
  field_simp <;> ring

theorem geometry : ∃cut : ℕ,∀d N : ℕ,cut≤d → d≤N →
    0≤H d ∧ H d≤H N ∧ H N≤(N.size:ℝ) := by
  obtain ⟨a,all⟩:=Filter.eventually_atTop.mp IntegerInputScales.geometry
  refine ⟨max a 3,fun d N old le=>?_⟩
  have gd:=all d ((le_max_left _ _).trans old)
  have gn:=all N (((le_max_left _ _).trans old).trans le)
  have d3 : 3≤d := (le_max_right _ _).trans old
  have d1 : 1<(d:ℝ) := by exact_mod_cast (by omega : 1<d)
  have logd:=log_pos d1
  have logle:=log_le_log (by linarith : 0<(d:ℝ)) (Nat.cast_le.mpr le)
  have ll : lam d≤lam N := log_le_log logd logle
  have dpos : 0≤H d := mul_nonneg (rpow_nonneg (zero_le_one.trans gd.1) _) (zero_le_one.trans gd.2.1)
  have npos : 0≤H N := mul_nonneg (rpow_nonneg (zero_le_one.trans gn.1) _) (zero_le_one.trans gn.2.1)
  have mono : (H d)^3≤(H N)^3 := by
    rw [cube gd.1 gd.2.1,cube gn.1 gn.2.1]
    exact mul_le_mul logle (pow_le_pow_left₀ (zero_le_one.trans gd.2.1) ll 2) (sq_nonneg _) (logd.le.trans logle)
  have small := rpow_le_rpow_of_exponent_le gn.1 (by norm_num : (1/3:ℝ)≤1)
  rw [rpow_one] at small
  have Hlog : H N≤log (N:ℝ) := (mul_le_mul_of_nonneg_right small (zero_le_one.trans gn.2.1)).trans_eq
    (by unfold D;exact div_mul_cancel₀ _ (by linarith only [gn.2.1] : lam N≠0))
  have p : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have up:=log_le_log p (show (N:ℝ)≤(2:ℝ)^N.size by exact_mod_cast (Nat.lt_size_self N).le)
  rw [log_pow] at up
  have log2le:=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg N.size)
  exact ⟨dpos,le_of_not_gt (fun h=>not_le_of_gt (pow_lt_pow_left₀ h npos (by decide : (3:ℕ)≠0)) mono),
    by linarith only [Hlog,up,log2le]⟩

theorem exponent_bound {N : ℕ} {c : ℝ} (pos : 0≤c) (hp : 0≤H N) (upper : H N≤N.size) :
    (exponent (exp (c*H N)):ℝ)≤(6+2*c)*(1+N.size) := by
  let C:=exp (c*H N)
  have one : 1≤C := Real.one_le_exp (mul_nonneg pos hp)
  have b:=(threshold C one).2
  have z:=log_lt_log (by positivity : 0<(2:ℝ)^exponent C) b
  rw [Real.log_pow,Real.log_mul (by norm_num) (exp_pos _).ne',Real.log_exp] at z
  have log8 : log (8:ℝ)≤3 := by
    rw [show (8:ℝ)=2^(3:ℕ) by norm_num,log_pow]
    have two : log (2:ℝ)≤1 := by simpa only [show (2:ℝ)-1=1 by norm_num] using log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num only [Nat.cast_ofNat]
    linarith only [two]
  have half : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans Real.log_two_gt_d9.le
  change (exponent C:ℝ)≤(6+2*c)*(1+(N.size:ℝ))
  have h : (exponent C:ℝ)≤6+2*c*(N.size:ℝ) := by
    linarith only [z,log8,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (exponent C)),mul_le_mul_of_nonneg_left upper pos]
  nlinarith only [h,(Nat.cast_nonneg N.size : (0:ℝ)≤N.size),pos]

end CompleteScheduleGeometry
set_option linter.hashCommand false in
#print axioms CompleteScheduleGeometry.geometry
