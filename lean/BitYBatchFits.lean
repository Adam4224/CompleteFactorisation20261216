module

public import BitYCutoffPrice
public import BitYBatchBase
public import PrintedSmallFactorCost

@[expose] public section

/-! Input sizes and batch preparation at the two rational cutoffs. -/
noncomputable section
namespace BitYBatchFits
open BitYBatch BitYCutoff Filter Real
open PrintedScheduleCoefficient (pivot)
open PrintedSmallFactorPreliminary (wordBits)
open LateAuxiliarySchedule (base epsilon baseRange)
open FifthOwnRationalPopulation (timeTop)
open IntegerInputScales (H)

variable {k : ℕ}

theorem pivot_lower (late : 15 ≤ k) : 19/10 ≤ pivot k := by
  have h : (95/100:ℝ) ≤ base k := (baseRange (by omega)).1
  have hn : 0 ≤ base k := by linarith only [h]
  have ep := e_pos k
  have hn' : 0 ≤ 4 * (3*base k/2) * (epsilon k)^3 := by positivity
  unfold pivot LateAuxiliarySchedule.charge LateAuxiliarySchedule.du
  linarith only [h,ep,hn',LatePrivateCutoffs.zetaPos k]

theorem word_fits (late : 15 ≤ k) :
    ∀ᶠ N : ℕ in atTop, wordBits N ≤ g k N := by
  have h : sqrt (500/1077:ℝ) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (by norm_num : (500/1077:ℝ) ≤ 1)
  have gap : (1001/1000:ℝ)*sqrt (500/1077:ℝ) < 3/2 := by linarith only [h]
  have big : (3/2:ℝ) < pivot k + epsilon k/4 :=
    by linarith only [pivot_lower late,e_pos k]
  filter_upwards [PrintedSmallFactorCost.wordLimit.eventually (gt_mem_nhds gap),
    lower (g_pos k) (g_limit late) big,timeTop.eventually_gt_atTop 0]
    with N hw hg hp
  by_cases hz : wordBits N = 0
  · exact hz ▸ Nat.zero_le _
  have pos : 0 < (wordBits N:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  apply Nat.cast_le.mp (le_trans _ hg)
  apply (log_le_log_iff pos (exp_pos _)).mp
  rw [log_exp]
  exact ((div_lt_iff₀ hp).mp hw).le

theorem g_le_input (late : 15 ≤ k) : ∀ᶠ N : ℕ in atTop, g k N ≤ N := by
  filter_upwards [batch_fits late 1 0,le_input late] with N h₁ h₂
  simp only [pow_zero,one_mul] at h₁
  omega

theorem packed_small (late : 15 ≤ k) : Poly (fun N => (pack k (g k N)).size) := by
  have h : Poly (fun N => (g k N).size) :=
    Poly.size.mono ((g_le_input late).mono fun _ h => Nat.size_le_size h)
  simp only [size_pack]
  exact ((Poly.const _).add h).add (Poly.const _)

theorem poly_fits (late : 15 ≤ k) {u : ℕ → ℕ} (hu : Poly u) :
    ∀ᶠ N : ℕ in atTop, u N * (g k N + 1) ≤ f k N := by
  obtain ⟨A,m,hh⟩ := hu
  filter_upwards [hh,batch_fits late A m] with N h₁ h₂
  rw [add_comm (g k N)]
  exact (Nat.mul_le_mul_right _ h₁).trans h₂

/-- M is the number of mounting instructions for the fixed code. -/
theorem bound_fits (late : 15 ≤ k) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ g k N →
      M + 93*n + 200*(N.size+k.size+(g k N).size+1)*(g k N+1) ≤ f k N := by
  have h : Poly (fun N => (g k N).size) :=
    Poly.size.mono ((g_le_input late).mono fun _ h => Nat.size_le_size h)
  have hu : Poly (fun N => (M + 93) + 200*(N.size+k.size+(g k N).size+1)) :=
    (Poly.const _).add ((Poly.const _).mul
      (((Poly.size.add (Poly.const _)).add h).add (Poly.const _)))
  filter_upwards [poly_fits late hu] with N he
  intro n hn
  rw [add_mul] at he
  apply le_trans _ he
  apply Nat.add_le_add_right
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))

end BitYBatchFits

set_option linter.hashCommand false in
#print axioms BitYBatchFits.word_fits
set_option linter.hashCommand false in
#print axioms BitYBatchFits.bound_fits
