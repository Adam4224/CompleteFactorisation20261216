module

public import RetainedPivotBudget
public import LateAuxiliaryExecutedOriginal

@[expose] public section

/-! Astra 6.2. A single raw auxiliary pool covers its whole prime alphabet
at an exponentially small failure price in the true input scale. -/
noncomputable section
namespace LateAuxiliaryPoolBudget
open Filter Real IntegerInputScales AuxiliaryPrintedScales
open LateAuxiliarySchedule
open MainInternalDepthFirst (budgetScale)
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000

abbrev upper (N : ℕ) := alphabet mainD 1024 N

theorem capacity : ∀ᶠ N : ℕ in atTop,(upper N:ℝ)*exp (H N)≤(2:ℝ)^N.size := by
  filter_upwards [AuxiliaryPointDensity.cap mainD 1024 (by norm_num [mainD]) (by norm_num),
    AuxiliaryActualRootLaw.wide 2052 (by norm_num),InputDegreeScale.sizeTop.eventually_ge_atTop 1] with N cap wide sz
  have xp : 0<upper N := by unfold upper alphabet; positivity
  have lim : log (upper N:ℝ)≤1025*H N := by simpa only [show (1024:ℝ)+1=1025 by norm_num] using cap _ xp le_rfl
  have root : sqrt (N.size:ℝ)≤(N.size:ℝ) := sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _,le_self_pow₀ (Nat.one_le_cast.mpr sz) (by decide : (2:ℕ)≠0)⟩
  have ln2 : (1/2:ℝ)≤log 2 := (by norm_num : (1/2:ℝ)≤0.6931471803).trans log_two_gt_d9.le
  have den := mul_le_mul_of_nonneg_left ln2 (Nat.cast_nonneg N.size : (0:ℝ)≤N.size)
  have sum : log (upper N:ℝ)+H N≤N.size*log 2 := by linarith only [wide,root,den,lim]
  have ex := exp_le_exp.mpr sum
  rw [exp_add,exp_log (Nat.cast_pos.mpr xp),←log_pow,exp_log (by positivity : (0:ℝ)<2^N.size)] at ex
  exact ex

theorem both : ∀ᶠ N : ℕ in atTop,(upper N:ℝ)*(1/2:ℝ)^N.size≤exp (-H N) ∧
    (upper N:ℝ)/budgetScale N≤exp (-H N) := by
  filter_upwards [capacity] with N cap
  have slack : (2:ℝ)^N.size≤(budgetScale N:ℝ) := by
    exact_mod_cast (show 2^N.size≤budgetScale N from by
      unfold budgetScale
      calc 2^N.size ≤ 16*2^N.size := by simpa only [one_mul] using (Nat.mul_le_mul_right (2^N.size) (by decide : 1≤16))
           _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hp : (0:ℝ)<2^N.size := by positivity
  have paid : (upper N:ℝ)/(2:ℝ)^N.size≤exp (-H N) := by
    rw [exp_neg,←one_div]
    exact (div_le_div_iff₀ hp (exp_pos _)).mpr (by simpa only [one_mul] using cap)
  refine ⟨?_,(div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp slack).trans paid⟩
  simpa only [one_div,one_mul,inv_pow,div_eq_mul_inv] using paid

end LateAuxiliaryPoolBudget
set_option linter.hashCommand false in
#print axioms LateAuxiliaryPoolBudget.both
