module

public import LateInputSeeds
public import PhysicalRationalEpochRate

@[expose] public section

/-! Astra 6.2. Keep the late auxiliary height in the actual rational
prime and offset packet rejection loss. The cost is paid once per slot. -/
noncomputable section
namespace LatePacketSurvival
open Filter Real FifthIncoming FifthOwnRationalPopulation FifthWindowCase
open FifthIncomingNormalization (M)
open LateAuxiliarySchedule (fieldHeight du)
open OriginalRationalFieldCap PhysicalRationalEpochTape PhysicalRationalEpochRate
open scoped Topology

def survival (k N : ℕ) := live (M N) N.size*(live (fieldHeight k N) N.size)^N.size

private theorem repeatLoss {a : ℝ} (h0 : 0≤a) (h1 : a≤1) (s : ℕ) :
    1-a^s≤(s:ℝ)*(1-a) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    have ha := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := s) h0 h1) (sub_nonneg.mpr h1)
    linarith only [ih,ha]

theorem original {k : ℕ} (late : 15≤k) (rh : RiemannHypothesis) :
    ∀ᶠ N : ℕ in atTop,1-((N.size:ℝ)+1)*slotPrice N≤survival k N ∧ 1/2≤survival k N := by
  have lt' : 12≤k:=by omega
  have auxTop:=AuxiliaryFieldGeometry.heightTop (du k) (LateAuxiliaryExecutionArithmetic.auxDegree lt').1
  filter_upwards [FifthIncomingPooledBudget.parentDenominatorLower rh,primeMargins,
    auxTop.eventually_ge_atTop 32,auxTop.eventually AuxiliaryFieldGeometry.priceSmall,
    LateAuxiliaryPrimeUniform.supports rh lt',tupleBudget 1 zero_lt_one,timeTop.eventually_ge_atTop (log 2)] with N main mp a32 ap auxEnv error H
  have mainN : M N≤N := by
    have h₁ : 1≤mainDegree N := (by decide : 1≤3).trans (ActualFieldDegree.rounding _).2.1
    have m0 : 0<M N := (by decide : 0<32).trans_le main.1
    exact (by simpa only [pow_one] using Nat.pow_le_pow_right m0 h₁ : M N≤(M N)^(mainDegree N)).trans (MainExecutedNormHeight.heightPow N)
  have pos : 0<N:=((by decide : 0<32).trans_le main.1).trans_le mainN
  let a:=live (M N) N.size
  let b:=live (fieldHeight k N) N.size
  have hb:=live_bounds (fieldHeight k N) N.size
  have ha:=live_bounds (M N) N.size
  have sx : 1-a≤slotPrice N:=slot_loss rh main.1 mainN mp.2.1 main.2.2.1
  have sy : 1-b≤slotPrice N:=slot_loss rh a32 (LateAuxiliaryExecutionArithmetic.heightLe k pos) ap auxEnv
  have gap := (repeatLoss hb.1 hb.2 N.size).trans (mul_le_mul_of_nonneg_left sy (Nat.cast_nonneg _))
  have scaled := mul_le_mul ha.2 gap (sub_nonneg.mpr (pow_le_one₀ (n := _) hb.1 hb.2)) zero_le_one
  change a*(1-b^N.size)≤1*((N.size:ℝ)*slotPrice N) at scaled
  have total : 1-((N.size:ℝ)+1)*slotPrice N≤survival k N := by
    change _≤a*b^N.size
    linarith only [scaled,sx]
  have small : ((N.size:ℝ)+1)*slotPrice N≤1/2 := by
    simp only [slotPrice,one_mul] at error ⊢
    apply error.trans
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (exp_log (by norm_num : (0:ℝ)<2)).symm.le.trans (exp_le_exp.mpr H)
  exact ⟨total,by linarith only [total,small]⟩
end LatePacketSurvival
set_option linter.hashCommand false in
#print axioms LatePacketSurvival.original
