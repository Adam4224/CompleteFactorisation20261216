module

public import NativeEulerJacobi
public import Mathlib.Data.Nat.Size

@[expose] public section

/-! Astra 6.2. Count modular multiplications in the actual Euler--Jacobi
binary exponentiation and bound the width before each reduction. -/
namespace NativeModularPowerClock
open NativeEulerJacobi

def meter {n : ℕ} (a : ZMod n) : ℕ→ZMod n×ℕ :=
  Nat.binaryRec (1,0) (fun bit k t =>
    if bit then (t.1*t.1*a,t.2+2) else
      if k=0 then t else (t.1*t.1,t.2+1))

theorem value {n : ℕ} (a : ZMod n) (e : ℕ) : (meter a e).1=binaryPower a e := by
  induction e using Nat.binaryRec with
  | zero => simp [meter,binaryPower]
  | bit bit e ih =>
    rw [meter,Nat.binaryRec_eq bit e (Or.inl (by simp)),binaryPower,
      Nat.binaryRec_eq bit e (Or.inl (by simp))]
    change (if bit then ((meter a e).1*(meter a e).1*a,(meter a e).2+2)
        else if e=0 then meter a e else ((meter a e).1*(meter a e).1,(meter a e).2+1)).1 =
        if bit then binaryPower a e*binaryPower a e*a else binaryPower a e*binaryPower a e
    cases bit
    · by_cases e0 : e=0
      · subst e; simp [meter,binaryPower]
      · simp only [Bool.false_eq_true,if_false,if_neg e0,ih]
    · simp only [if_true,ih]

theorem count {n : ℕ} (a : ZMod n) (e : ℕ) : (meter a e).2≤2*e.size := by
  induction e using Nat.binaryRec with
  | zero => simp [meter]
  | bit bit e ih =>
    by_cases hz : Nat.bit bit e=0
    · simp [hz,meter,Nat.binaryRec_zero]
    · rw [meter,Nat.binaryRec_eq bit e (Or.inl (by simp)),Nat.size_bit hz]
      change (if bit then ((meter a e).1*(meter a e).1*a,(meter a e).2+2)
          else if e=0 then meter a e else ((meter a e).1*(meter a e).1,(meter a e).2+1)).2 ≤ 2*(e.size+1)
      cases bit
      · by_cases ez : e=0
        · simp [ez,meter]
        · simp only [Bool.false_eq_true,if_false,if_neg ez]; omega
      · simp only [if_true]; omega

theorem euler_count (n a : ℕ) : (meter (a : ZMod n) (n/2)).2≤2*n.size :=
  (count _ _).trans (Nat.mul_le_mul_left _ (Nat.size_le_size (Nat.div_le_self _ _)))

theorem product_width {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x.val*y.val).size≤2*n.size := by
  have px := (ZMod.val_lt x).trans (Nat.lt_size_self n)
  have py := (ZMod.val_lt y).trans (Nat.lt_size_self n)
  have powp : 0<2^n.size := by positivity
  apply Nat.size_le.mpr
  rw [two_mul,pow_add]
  exact (Nat.mul_le_mul_right _ px.le).trans_lt (Nat.mul_lt_mul_of_pos_left py powp)

end NativeModularPowerClock
