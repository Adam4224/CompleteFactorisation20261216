module

public import PrivateBoundedGauss

@[expose] public section

/-! Control the transformation matrices used in the actual chronological
slot. The trace never increases under the chosen integral shear. -/
namespace BitYRetainGauss
open EllipticGaussReduction EllipticReducedKronecker
open PrivateBoundedGauss
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
variable {q : Form} {B : Basis} {m : ℤ}


def Room (q : Form) (B : Basis) : Prop :=
  first q B + second q B ≤ q.1 + q.2.2

def shift (q : Form) (B : Basis) : ℤ :=
  -((mixed q B + first q B - 1)/(2*first q B))

theorem start (q : Form) : Room q identity := by
  simp [Room,first,second,value,identity]

theorem Room.turn (r : Room q B) : Room q (quarter B) := by
  unfold Room
  rw [quarter_first,quarter_second,add_comm]
  exact r

theorem shear_gain {a b k : ℤ} (ha : 0<a) (lo : -a<b+2*a*k) (hi : b+2*a*k≤a) :
    b*k+a*k^2≤0 := by
  rcases lt_trichotomy k 0 with h|h|h
  · have l := mul_le_mul_of_nonpos_right lo.le h.le
    have e := mul_le_mul_of_nonneg_left (show k≤-1 by omega) ha.le
    have f := mul_le_mul_of_nonpos_right e h.le
    linarith only [l,f]
  · simp [h]
  · have l := mul_le_mul_of_nonneg_right hi h.le
    have e := mul_le_mul_of_nonneg_left (show 1≤k by omega) ha.le
    have f := mul_le_mul_of_nonneg_right e h.le
    linarith only [l,f]

theorem center_le (p : 0<first q B) : second q (center q B) ≤ second q B := by
  have c := center_centered p
  let k := shift q B
  change -first q B < cross q (shear B k) ∧ cross q (shear B k) ≤ first q B at c
  rw [crossShear] at c
  have e := shear_gain (k:=k) p c.1 c.2
  change second q (shear B k) ≤ _
  rw [second_shear,add_assoc]
  exact add_le_of_nonpos_right e

structure Positive (q : Form) : Prop where
  lead : 0<q.1
  disc_neg : disc q<0

variable (h : Positive q)
include h

theorem Positive.left (B : Basis) : 0<first q B :=
  value_pos h.lead h.disc_neg (first_nonzero B)

theorem Positive.right (B : Basis) : 0<second q B :=
  value_pos h.lead h.disc_neg (second_nonzero B)

theorem Positive.third : 0<q.2.2 := by
  simpa [second,value,identity] using h.right identity

theorem Room.centered (r : Room q B) : Room q (center q B) := by
  unfold Room
  rw [center_first]
  exact (add_le_add le_rfl (center_le (h.left B))).trans r

theorem Room.single (r : Room q B) : Room q (step q B) := by
  unfold step
  split
  · exact r
  · exact r.turn.centered h

theorem Room.triple (r : Room q B) : Room q (block q B) :=
  ((r.single h).single h).single h

theorem Room.run_bound (r : Room q B) (n : ℕ) : Room q (run q n B) := by
  induction n generalizing B with
  | zero => exact r
  | succ n ih =>
    rw [run]
    split
    · exact r
    · exact ih (r.triple h)

theorem Room.order (r : Room q B) : Room q (ordered q B) := by
  unfold ordered
  split
  · exact r.turn.centered h
  · exact r

omit h in
theorem Room.tie (r : Room q B) : Room q (fixTie q B) := by
  unfold fixTie
  split
  · exact r.turn
  · exact r

theorem final_room : Room q (reduce q) :=
  ((((start q).centered h).run_bound h _).order h).tie

end BitYRetainGauss
#print axioms BitYRetainGauss.final_room
