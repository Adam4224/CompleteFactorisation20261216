module

public import NativeJacobiClock
public import Mathlib.Data.Nat.Size
public import NativeModularPowerClock

@[expose] public section

/-! Astra 6.2. A clock for the exact bounded prime test. Count each
Euclidean node, Jacobi node and modular multiplication, then charge their
standard padded schoolbook word-operation envelope. -/
namespace NativePrimeInstructionClock

open NativeEulerJacobi
set_option maxHeartbeats 1400000

def gcdMeter (a b : ℕ) : ℕ×ℕ :=
  if z : a=0 then (b,1) else
    let h := gcdMeter (b%a) a
    (h.1,h.2+1)
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero z)

theorem gcd_value (a b : ℕ) : (gcdMeter a b).1=a.gcd b := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rw [gcdMeter]
    by_cases z : a=0
    · simp [z]
    · rw [dif_neg z,Nat.gcd_rec]
      exact ih (b%a) (Nat.mod_lt b (Nat.pos_of_ne_zero z)) a

theorem gcd_rank (a b : ℕ) : (gcdMeter a b).2≤NativeJacobiClock.rank a b+1 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    rw [gcdMeter]
    by_cases z : a=0
    · simp only [dif_pos z]; omega
    · rw [dif_neg z]
      have ac := Nat.pos_of_ne_zero z
      have small := ih (b%a) (Nat.mod_lt b ac) a
      have drops := NativeJacobiClock.rank_decreases_of_mod (b:=b) ac
      change (gcdMeter (b%a) a).2+1≤_
      omega

theorem gcd_count (a b : ℕ) : (gcdMeter a b).2≤2*a.size+2 := by
  apply (gcd_rank a b).trans
  unfold NativeJacobiClock.rank
  split <;> omega

/-- At most 32 padded word instructions per reciprocity node, eight
per Euclidean node, and four per modular multiply. The final linear
term pays for the exponent scan, branching and small operations. -/
def meteredBase (n a : ℕ) : Bool×ℕ :=
  let g := gcdMeter a n
  let overhead := 16*(n.size+1)
  if g.1=1 then
    let j := NativeJacobiClock.meter a n
    let e := NativeModularPowerClock.meter (a:ZMod n) (n/2)
    (decide (e.1=(j.1:ZMod n)),8*g.2+32*j.2+4*e.2+overhead)
  else (false,8*g.2+overhead)

theorem base_value (n a : ℕ) (n1 : 1<n) (no : Odd n) :
    (meteredBase n a).1=atBase n a := by
  unfold meteredBase atBase Nat.Coprime
  simp only [gcd_value,NativeModularPowerClock.value,NativeJacobiClock.value _ _ n1 no]
  by_cases g : a.gcd n=1 <;> simp [g]

theorem base_bound {n a : ℕ} (np : 0<n) (an : a≤n) :
    (meteredBase n a).2 ≤ 128*(n.size+1) := by
  have gn := (gcd_count a n).trans (show 2*a.size+2≤2*n.size+2 by have gx := Nat.size_le_size an; omega)
  have jn := NativeJacobiClock.count a n np
  have en := NativeModularPowerClock.euler_count n a
  unfold meteredBase
  dsimp only
  split
  · change 8*(gcdMeter a n).2+32*(NativeJacobiClock.meter a n).2+
      4*(NativeModularPowerClock.meter (a:ZMod n) (n/2)).2+16*(n.size+1)≤_
    omega
  · change 8*(gcdMeter a n).2+16*(n.size+1)≤_
    omega

def meteredScan (n : ℕ) : ℕ→Bool×ℕ
  | 0 => (true,0)
  | k+1 =>
    let a := meteredBase n (k+1)
    if a.1 then
      let b := meteredScan n k
      (b.1,a.2+b.2)
    else (false,a.2)

theorem scan_value (n k : ℕ) (n1 : 1<n) (no : Odd n) :
    (meteredScan n k).1=scan n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [meteredScan,scan]
    simp only [base_value _ _ n1 no]
    cases atBase n (k+1) <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.false_and,
      Bool.true_and,ih]

theorem scan_bound {n k : ℕ} (np : 0<n) (kn : k≤n) :
    (meteredScan n k).2≤k*(128*(n.size+1)) := by
  induction k with
  | zero => simp [meteredScan]
  | succ k ih =>
    have kn' : k≤n := by omega
    have sb := ih kn'
    have ab := base_bound np kn
    rw [meteredScan,Nat.succ_mul]
    dsimp only
    split
    · exact (Nat.add_le_add ab sb).trans_eq (Nat.add_comm _ _)
    · exact ab.trans (Nat.le_add_left _ _)

def meteredTest (C n : ℕ) : Bool×ℕ :=
  if n=2 then (true,16*(n.size+1)) else
  if n<2 ∨ Even n then (false,16*(n.size+1)) else
    let s := meteredScan n (bound C n)
    (s.1,s.2+16*(n.size+1))

theorem test_value (C n : ℕ) : (meteredTest C n).1=test C n := by
  unfold meteredTest test
  split_ifs with n2 bypass
  · rfl
  · rfl
  · have twole : 2≤n := not_lt.mp (fun h => bypass (Or.inl h))
    exact scan_value _ _ (Nat.succ_le_iff.mp twole) (Nat.not_even_iff_odd.mp (fun h => bypass (Or.inr h)))

theorem test_bound (C n : ℕ) :
    (meteredTest C n).2≤128*(C+1)*(n.size+1)^6 := by
  let b:=n.size+1
  have bz : 0<b := by dsimp only [b]; omega
  have bp : b≤b^6 := by
    simpa only [pow_one] using Nat.pow_le_pow_right bz (show 1≤6 by decide)
  have base : 16*b≤128*b^6 := by omega
  have sumEq : 128*C*b^6+128*b^6 = 128*(C+1)*b^6 := by ring
  unfold meteredTest
  split_ifs with neq bypass
  · change 16*b≤_
    exact base.trans ((Nat.le_add_left _ _).trans_eq sumEq)
  · change 16*b≤_
    exact base.trans ((Nat.le_add_left _ _).trans_eq sumEq)
  · have np : 0<n := (by decide : 0<2).trans_le (not_lt.mp (fun h=>bypass (Or.inl h)))
    have s := scan_bound np (bound_lt C np).le
    have a := (min_le_right (n-1) (C*b^5))
    have cap : (meteredScan n (bound C n)).2≤128*C*b^6 := by
      apply s.trans
      calc
        _ ≤ (C*b^5)*(128*b) := Nat.mul_le_mul_right _ a
        _ = _ := by ring
    exact (Nat.add_le_add cap base).trans_eq sumEq

/-- Charge a padded schoolbook word instruction by the square of its
bit width. The fixed machine constant itself fits in this padding. -/
def bitClock (C n : ℕ) :=
  (meteredTest C n).2 * (8*(n.size+1)+C.size)^2

theorem bitClock_bound (C n : ℕ) :
    bitClock C n≤128*(C+1)*(8+C.size)^2*(n.size+1)^8 := by
  let b := n.size+1
  have w : 8*b+C.size≤(8+C.size)*b := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by dsimp [b]; omega)) _
  calc bitClock C n ≤ (128*(C+1)*b^6)*(((8+C.size)*b)^2) :=
          Nat.mul_le_mul (test_bound C n) (Nat.pow_le_pow_left w 2)
       _ = _ := by dsimp only [b]; ring

end NativePrimeInstructionClock
