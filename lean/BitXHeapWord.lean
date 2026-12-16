module

public import BitEpochCostCutoff

@[expose] public section

/-!
Low digits come first. The only arithmetic on a pointer used by the supervisor
is equality and ripple increment. The countdown uses ripple decrement.
A terminal verification uses the same one-bit subtractor, with one pass per
input digit. The result of a bit scan is interpreted by `value` only in the
specification and on output.
-/
namespace BitXHeap
set_option autoImplicit false

abbrev Word := List Bool

def value : Word → ℕ
  | [] => 0
  | b :: bs => 2 * value bs + b.toNat

def encode : ℕ → ℕ → Word
  | 0, _ => []
  | w+1, n => decide (n % 2 = 1) :: encode w (n/2)

@[simp] theorem encode_length (w n : ℕ) : (encode w n).length = w := by
  induction w generalizing n <;> simp [encode, *]

theorem value_bound (x : Word) : value x < 2 ^ x.length := by
  induction x with
  | nil => decide
  | cons b x ih =>
    rw [List.length_cons, pow_succ, value]
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

theorem value_encode {w n : ℕ} (h : n < 2 ^ w) : value (encode w n) = n := by
  induction w generalizing n with
  | zero => simp only [pow_zero] at h; simp [value, encode, show n = 0 by omega]
  | succ w ih =>
    rw [pow_succ] at h
    rw [encode, value, ih (n := n/2) (by omega)]
    by_cases m : n % 2 = 1 <;> simp only [m, decide_true, decide_false, Bool.toNat_true,
      Bool.toNat_false] <;> omega

@[simp] theorem encode_value (x : Word) : encode x.length (value x) = x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons, encode, value, show (2 * value x + b.toNat) / 2 = value x by
      cases b <;> simp; omega, ih]
    cases b <;> simp

theorem word_eq {x y : Word} (hlen : x.length = y.length) (h : value x = value y) : x = y :=
  (encode_value x).symm.trans (by rw [hlen,h,encode_value])

theorem value_append (x y : Word) : value (x ++ y) = value x + 2^x.length * value y := by
  induction x with
  | nil => simp [value]
  | cons b x ih => rw [List.cons_append, value, value, ih, List.length_cons, pow_succ]; ring

theorem value_take {x : Word} {w : ℕ} (h : value x < 2 ^ w) :
    value (x.take w) = value x := by
  by_cases len : x.length ≤ w
  · rw [List.take_of_length_le len]
  have split := value_append (x.take w) (x.drop w)
  rw [List.take_append_drop, List.length_take, min_eq_left (by omega)] at split
  by_cases hz : value (x.drop w) = 0
  · rw [hz, mul_zero] at split
    omega
  have ge := Nat.mul_le_mul_left (2 ^ w) (show 1 ≤ value (x.drop w) by omega)
  omega

def inc : Word → Word
  | [] => []
  | false :: x => true :: x
  | true :: x => false :: inc x

@[simp] theorem inc_length (x : Word) : (inc x).length = x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> simp [inc, ih]

theorem value_inc {x : Word} (h : value x + 1 < 2 ^ x.length) :
    value (inc x) = value x + 1 := by
  induction x with
  | nil => simp [value] at h
  | cons b x ih =>
    cases b
    · simp [inc, value]
    · rw [List.length_cons, pow_succ, value, Bool.toNat_true] at h
      rw [inc, value, value, ih (by omega)]
      simp; omega

theorem inc_encode {w n : ℕ} (h : n + 1 < 2^w) : inc (encode w n) = encode w (n+1) := by
  have e := value_encode (n := n) (w := w) (by omega)
  apply word_eq (by simp)
  rw [value_inc (by rw [encode_length,e]; exact h), e, value_encode h]

/-- Output digit and outgoing borrow of one full subtractor. -/
def subDigit (x y c : Bool) : Bool × Bool :=
  (xor (xor x y) c, (!x && (y || c)) || (y && c))

theorem subDigit_eq (x y c : Bool) :
    x.toNat + 2 * (subDigit x y c).2.toNat =
      y.toNat + c.toNat + (subDigit x y c).1.toNat := by
  cases x <;> cases y <;> cases c <;> decide

def sub : Word → Word → Bool → Word × Bool
  | [], _, c => ([], c)
  | x :: xs, ys, c =>
    let t := subDigit x (ys.headD false) c
    let r := sub xs ys.tail t.2
    (t.1 :: r.1, r.2)

@[simp] theorem sub_length (x y : Word) (c : Bool) : (sub x y c).1.length = x.length := by
  induction x generalizing y c <;> simp [sub, *]

theorem sub_eq (x y : Word) (c : Bool) (h : y.length ≤ x.length) :
    value x + 2^x.length * (sub x y c).2.toNat =
      value y + c.toNat + value (sub x y c).1 := by
  induction x generalizing y c with
  | nil => simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at h
           subst y; simp [sub,value]
  | cons b x ih =>
    have aux : value y = 2 * value y.tail + (y.headD false).toNat := by
      cases y <;> rfl
    have t := ih y.tail (subDigit b (y.headD false) c).2
      (by simp only [List.length_tail]; rw [List.length_cons] at h; omega)
    have u := subDigit_eq b (y.headD false) c
    rw [sub, List.length_cons, pow_succ, mul_right_comm, aux, value, value]
    simp only []
    omega

theorem sub_borrow (x y : Word) (h : y.length ≤ x.length) :
    (sub x y false).2 = true ↔ value x < value y := by
  have e := sub_eq x y false h
  have z := value_bound (sub x y false).1
  rw [sub_length] at z
  cases hb : (sub x y false).2 <;> rw [hb] at e <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] at e <;> simp <;> omega

theorem sub_value (x y : Word) (h : y.length ≤ x.length) (le : value y ≤ value x) :
    value (sub x y false).1 = value x - value y := by
  have e := sub_eq x y false h
  have z : (sub x y false).2 = false := by
    simpa using mt (sub_borrow x y h).mp (not_lt.mpr le)
  rw [z, Bool.toNat_false, Nat.mul_zero] at e
  omega

def dec (x : Word) : Word := (sub x [] true).1

theorem dec_encode {w n : ℕ} (h : n + 1 < 2^w) : dec (encode w (n+1)) = encode w n := by
  let x := encode w (n+1)
  have ex : value x = n+1 := value_encode h
  have e := sub_eq x [] true (Nat.zero_le _)
  have z := value_bound (sub x [] true).1
  rw [sub_length] at z
  apply word_eq (by simp [dec])
  rw [value_encode (n := n) (w := w) (by omega)]
  change value (sub x [] true).1 = n
  cases hb : (sub x [] true).2 <;> rw [hb] at e <;>
    simp only [value, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] at e <;> omega

end BitXHeap
