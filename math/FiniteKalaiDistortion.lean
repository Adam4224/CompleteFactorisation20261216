module

public import FairKalaiRetention
public import KalaiVisitMean

@[expose] public section

/-! Astra 6.2. Uniform distortion of the original fair sampler before
a fixed visit cap. The bounds are per history and hence apply to every
selection of prime products, including an adaptively specified set
fixed by earlier fair bits. -/
noncomputable section
namespace FiniteKalaiDistortion
open FairStoppedSuffix FairStoppedSuffix.Reader FairKalaiIndex KalaiExactCoin KalaiFactoredBits KalaiPhysicalFactored
open Finset
open scoped BigOperators Classical

def good (b : ℕ) : ℝ := 1-(1/2:ℝ)^b

theorem range_good (b : ℕ) : 0≤good b ∧ good b≤1 := by
  unfold good
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (n := _) (by norm_num) (by norm_num)),sub_le_self _ (pow_nonneg (by norm_num) _)⟩

theorem atom (m b : ℕ) (pos : 0<m) :
    good b*(m:ℝ)⁻¹≤cappedIndexMass m b ∧ cappedIndexMass m b≤(m:ℝ)⁻¹ := by
  have unit:=FairKalaiIndex.law m pos b (fun _=>1)
  rw [mean_const] at unit
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at unit
  have hp : 0<(block m:ℝ) := Nat.cast_pos.mpr (pos.trans_le (block_bounds m pos).1)
  have raw : (block m:ℝ)<2*(m:ℝ) := by exact_mod_cast (block_bounds m pos).2
  have half : reject m≤1/2 := by
    unfold reject
    linarith only [(le_div_iff₀ hp).mpr (by linarith only [raw] : (1/2:ℝ)*(block m:ℝ)≤(m:ℝ))]
  have nn : 0≤reject m := sub_nonneg.mpr ((div_le_one hp).mpr (Nat.cast_le.mpr (block_bounds m pos).1))
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr pos
  constructor
  · rw [←div_eq_mul_inv,div_le_iff₀ mp]
    unfold good
    linarith only [unit,pow_le_pow_left₀ nn half b]
  · rw [←one_div,le_div_iff₀ mp]
    linarith only [unit,pow_nonneg nn b]

theorem history (b t m : ℕ) (pos : 0<m) (h : History t m) :
    0≤historyWeight t m h ∧
    (good b)^t*historyWeight t m h≤cappedBitHistoryMass b t m h ∧
    cappedBitHistoryMass b t m h≤historyWeight t m h := by
  have mp : 0≤(m:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have g:=range_good b
  have q:=atom m b pos
  induction t generalizing m with
  | zero => exact h.elim
  | succ t ih =>
    change Unit ⊕ (Σ j : Next m, History t j.val) at h
    rcases h with _ | ⟨j,h⟩
    · simp only [historyWeight,cappedBitHistoryMass]
      have powle : good b^(t+1)≤good b := by
        rw [pow_succ]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ (n := t) g.1 g.2) g.1
      exact ⟨mp,(mul_le_mul_of_nonneg_right powle mp).trans q.1,q.2⟩
    · have jp : 0<j.val := (by decide : 0<2).trans_le (mem_Icc.mp j.property).1
      obtain ⟨p,l,u⟩:=ih j.val jp h (inv_nonneg.mpr (Nat.cast_nonneg _)) (atom j.val b jp)
      simp only [historyWeight,cappedBitHistoryMass,pow_succ]
      have w:=mul_nonneg (pow_nonneg g.1 t) p
      have low:=mul_le_mul q.1 l w ( (mul_nonneg g.1 mp).trans q.1)
      have hi:=mul_le_mul q.2 u (w.trans l) mp
      exact ⟨mul_nonneg mp p,(by convert low using 1; ring),hi⟩

theorem retained (b t M k : ℕ) (valid : k∈Icc 1 M) :
    good b^(t+1)*KalaiCappedDraw.retained t M k≤
      (FairKalaiRetention.retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0) ∧
    (FairKalaiRetention.retain M b t).mean (fun z=>if returnsProduct k z then 1 else 0)≤
      KalaiCappedDraw.retained t M k := by
  have mp:= (mem_Icc.mp valid).1.trans (mem_Icc.mp valid).2
  have l : good b^t*physicalAttempt t M 1 M k≤cappedBitAttemptMass b t M 1 M k := by
    unfold physicalAttempt cappedBitAttemptMass
    rw [Finset.mul_sum]
    exact sum_le_sum (fun h _=> by split_ifs <;> simp_all only [mul_zero,le_refl,(history b t M mp h).2.1])
  have u : cappedBitAttemptMass b t M 1 M k≤physicalAttempt t M 1 M k := by
    unfold physicalAttempt cappedBitAttemptMass
    exact sum_le_sum (fun h _=>by split_ifs <;> simp_all only [le_refl,(history b t M mp h).2.2])
  have a : 0≤physicalAttempt t M 1 M k := by
    apply sum_nonneg
    intro h _
    split_ifs
    · exact (history b t M mp h).1
    · exact le_rfl
  have kk : 0≤(k:ℝ) := Nat.cast_nonneg _
  have nn : 0≤(M:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have ap:=atom M b mp
  have g:=range_good b
  have l2:=mul_le_mul_of_nonneg_right ap.1 kk
  have u2:=mul_le_mul_of_nonneg_right ap.2 kk
  have lower:=mul_le_mul l l2 (mul_nonneg (mul_nonneg g.1 nn) kk) ((mul_nonneg (pow_nonneg g.1 _) a).trans l)
  have upper:=mul_le_mul u u2 ((mul_nonneg (mul_nonneg g.1 nn) kk).trans l2) a
  rw [FairKalaiRetention.mass M b t k valid,KalaiCappedDraw.retained,if_pos valid,←physical_attempt,pow_succ,div_eq_inv_mul]
  exact ⟨(by convert lower using 1;ring),upper⟩

end FiniteKalaiDistortion
set_option linter.hashCommand false in
#print axioms FiniteKalaiDistortion.history
