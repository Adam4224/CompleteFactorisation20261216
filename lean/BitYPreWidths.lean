module

public import BitYArithmeticPow
public import BitCantorPaidTreeBound
public import BitDirectJoinedPaidAttempt
public import LateInternalCutoffCost

@[expose] public section

/-! Width bounds for the ordinary binary arguments to the actual genus
preliminary. The number of stages and trial packets can be large, but
their counters are binary inputs to the evaluator. -/
namespace BitYPre

set_option maxRecDepth 2000

open BitYArithmetic (size_add size_mul size_pow)
open GuardedCantorRecognition (cutoff cutoffBits cutoffBitsExact)

theorem cutoffBits_le (y : ℕ) : cutoffBits y ≤ y.size := by
  have hs : y.size.size ≤ y.size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := y.size))
  rw [cutoffBitsExact]
  apply Nat.ceil_le.mpr
  apply (Real.sqrt_le_iff).mpr
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [← Nat.cast_pow]
  exact (Nat.cast_le (α := ℝ)).mpr (by rw [pow_two]; exact Nat.mul_le_mul_left _ hs)

theorem cutoff_width {N : ℕ} (pos : 0 < N) : (BitDirectJoinedPaidAttempt.cutoff N).size ≤ N.size := by
  rw [BitDirectJoinedPaidAttempt.cutoff_eq pos,PrintedSmallFactorPreliminary.cutoff,Nat.size_pow]
  exact LateInternalCutoffCost.topPlus pos

theorem stage_width {N : ℕ} (pos : 0 < N) : (cutoff (BitDirectJoinedPaidAttempt.cutoff N)).size ≤ N.size+1 := by
  rw [cutoff,Nat.size_pow]
  exact Nat.add_le_add_right ((cutoffBits_le _).trans (cutoff_width pos)) 1

theorem trial_width (u L : ℕ) : (SmallPart.trials u L).size ≤ 2*u+L.size+1 := by
  have exp : SmallPart.ceilDiv (1001*u) 1000 ≤ 2*u := by
    unfold SmallPart.ceilDiv
    by_cases hu : u=0
    · subst u; decide
    · apply Nat.div_le_of_le_mul
      omega
  unfold SmallPart.trials
  exact (size_mul _ _).trans (by rw [Nat.size_pow]; omega)

theorem preliminary_trial_width {N : ℕ} (pos : 0 < N) :
    (SmallPart.trials (cutoffBits (BitDirectJoinedPaidAttempt.cutoff N)) N.size).size ≤ 3*N.size+1 := by
  have h := trial_width (cutoffBits (BitDirectJoinedPaidAttempt.cutoff N)) N.size
  have cap := (cutoffBits_le _).trans (cutoff_width pos)
  have sz : N.size.size ≤ N.size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := N.size))
  omega

theorem rootSearch_interval (a k n lo : ℕ) :
    lo ≤ SmallFactorPreparation.rootSearch a k n lo ∧ SmallFactorPreparation.rootSearch a k n lo < lo+2^n := by
  induction n generalizing lo with
  | zero => simp [SmallFactorPreparation.rootSearch]
  | succ n ih =>
    rw [SmallFactorPreparation.rootSearch,pow_succ]
    split
    · have h := ih (lo+2^n)
      omega
    · have h := ih lo
      omega

theorem midpoint_width {base lo left : ℕ} (room : lo+2^(left+1) ≤ 2^base) :
    (lo+2^left).size ≤ base := by
  apply Nat.size_le.mpr
  rw [pow_succ] at room
  have h : 0 < 2^left := Nat.pow_pos (by decide)
  omega

theorem root_power_width {a k b i : ℕ} (h : k ≤ a.size) (room : b.size ≤ a.size) (hi : i ≤ k) :
    (b^i).size ≤ a.size^2+1 := by
  refine (size_pow b i).trans (Nat.add_le_add_right ?_ 1)
  rw [pow_two]
  exact Nat.mul_le_mul (hi.trans h) room

theorem scalar_width {a : ℕ} (pos : 0 < a) (l : ℕ) :
    (BitCantorStageCursor.scalar a l).size ≤ 2*a.size+6 := by
  have h : BitCantorStageCursor.scalar a l ≤ 16*a^2 :=
    Nat.pow_log_le_self l (Nat.mul_ne_zero (by decide) (pow_ne_zero 2 pos.ne'))
  exact (Nat.size_le_size h).trans <| (size_mul 16 (a^2)).trans <|
    by have sz := size_pow a 2; rw [show (16:ℕ).size = 5 by decide]; omega

end BitYPre
