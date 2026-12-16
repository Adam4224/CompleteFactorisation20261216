module

public import BitYDigitSigned

@[expose] public section

/-! Centered digits of a single-field base. Skip precisely the more
significant positions. Out-of-range queries use the final residual,
as in the source function. -/
namespace BitYDigit
open BitOrderedBaseSeed (digits centered)
set_option maxHeartbeats 3300000

def step (q r j : ℕ) (z : ℤ) := (z-centered q r j z*(r:ℤ)^j)/(q:ℤ)
def move (q r d : ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => z
  | t+1 => step q r (d-t) (move q r d z t)
def stop (d i : ℕ) := if i ≤ d then i else 0

theorem residual (q r d : ℕ) (z : ℤ) (i t : ℕ) (ok : t ≤ d-stop d i) :
    digits q r d z i = digits q r (d-t) (move q r d z t) i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have diff : i ≠ d-t := by unfold stop at ok; split at ok <;> omega
    rw [ih (by omega),move]
    have e : d-t = d-(t+1)+1 := by omega
    rw [e] at diff ⊢
    simp only [digits,step,ite_eq_right diff]

theorem result (q r d : ℕ) (z : ℤ) (i : ℕ) :
    let j := stop d i
    let u := move q r d z (d-j)
    digits q r d z i = if j ≤ 0 then u else centered q r j u := by
  dsimp only
  have le : stop d i ≤ d := by unfold stop; split <;> omega
  rw [residual q r d z i (d-stop d i) le_rfl,Nat.sub_sub_self le]
  generalize h : stop d i = j
  cases j with
  | zero => rfl
  | succ j =>
    have e : i = j+1 := by unfold stop at h; split at h <;> omega
    simp only [digits,ite_eq_left e,ite_eq_right (show ¬ j+1 ≤ 0 by omega)]

theorem size_step (q r j d : ℕ) (z : ℤ) (le : j ≤ d) :
    (step q r j z).natAbs ≤ z.natAbs + q*(r+1)^d := by
  cases q with
  | zero => simp [step]
  | succ q =>
    unfold step
    apply (Int.natAbs_ediv_le_natAbs _ _).trans
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    have small : (centered (q+1) r j z).natAbs ≤ q+1 :=
      (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)
    exact Nat.add_le_add_left (Nat.mul_le_mul small
      ((Nat.pow_le_pow_left (Nat.le_succ r) j).trans (Nat.pow_le_pow_right (by omega) le))) _

theorem size_move (q r d : ℕ) (z : ℤ) (t : ℕ) :
    (move q r d z t).natAbs ≤ z.natAbs+t*(q*(r+1)^d) := by
  induction t with
  | zero => simp [move]
  | succ t ih =>
    rw [move,Nat.succ_mul,← Nat.add_assoc]
    exact (size_step _ _ _ d _ (Nat.sub_le _ _)).trans (Nat.add_le_add_right ih _)

end BitYDigit
set_option linter.hashCommand false in
#print axioms BitYDigit.result
