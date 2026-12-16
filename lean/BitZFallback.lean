module

public import BitZTrial

@[expose] public section

/-! In round m the untested candidates start at 2^m. After a miss
the next cursor is 2^(m+1), so no large cross-round state is needed. -/
namespace BitZTrial
open BitXHeap
open BitZControl (power power_value)
open PrintedDovetailRound (fallback)
open PersistentTrialDivision (Progress scan result)
set_option maxHeartbeats 2200000

def width (N m : ℕ) := N.size+m+2

def position (m : ℕ) := Progress.searching (2^m)

def trial (N m : ℕ) :=
  let v := width N m
  let x := BitZBinary.pad v (encode N.size N)
  let d := BitZBinary.pad v (power m)
  loop x d d

theorem trial_eq (N m : ℕ) :
    let a := trial N m
    let v := width N m
    a.1.map value = answer (scan N (2^m) (position m)) ∧
      a.2.draws = 0 ∧ a.2.price 32 v ≤ (2^m+1)*((v+2)*(8*sweepMax 32 v)) := by
  have fit : N.size ≤ width N m := by unfold width; omega
  have room : (power m).length ≤ width N m := by simp [power,width]; omega
  have pow : 2^m+2^m < 2^(width N m) := by
    rw [← Nat.mul_two,← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) (by unfold width; omega)
  unfold trial
  dsimp only
  rw [BitZBinary.pad_eq _ _ (by rw [encode_length]; exact fit),
    BitZBinary.pad_eq _ _ room,value_encode (Nat.lt_size_self _),power_value]
  exact correct ((Nat.lt_size_self N).trans_le (Nat.pow_le_pow_right (by decide) fit)) pow

theorem returned (N m : ℕ) :
    (trial N m).1.map value = (fallback N (2^m) (position m)).1.map Subtype.val ∧
    ((fallback N (2^m) (position m)).1 = none →
      (fallback N (2^m) (position m)).2 = position (m+1)) := by
  rw [(trial_eq N m).1]
  have h := result N (2^m) (2^m)
  unfold fallback position
  cases e : scan N (2^m) (.searching (2^m)) with
  | found d =>
    rw [e] at h
    have good : 1 < d ∧ d < N ∧ d ∣ N := h.1
    simp [good,answer]
  | searching d =>
    rw [e] at h
    have eq : d = 2^(m+1) := by rw [h.1,pow_succ,Nat.mul_two]
    simp [eq,answer]

end BitZTrial

set_option linter.hashCommand false in
#print axioms BitZTrial.returned
