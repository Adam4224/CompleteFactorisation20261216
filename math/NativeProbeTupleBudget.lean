module

public import NativeProbePrintedBudget

@[expose] public section

/-! Astra 6.2. The printed number of probes and the strict finite price
for simultaneous misses, entirely by integer comparisons. -/
namespace NativeProbeTupleBudget

open NativeProbePrintedBudget
open scoped Classical

theorem printed_count_room (nb d H : ℕ) (hd : 0 < d) :
    let k := printedCount nb d H
    128*(nb+1)*H*2^k ≤ 3^k := by
  intro k
  let a := ProbeClassAllowance.bits (2*H)
  let b := Nat.clog 2 (64*(nb+1))
  let m := a+b+1
  have c : 2*m ≤ k := by
    change 2*m ≤ (20*d)*m
    apply Nat.mul_le_mul_right
    omega
  have ch : H ≤ 2^a := by
    have t := Nat.lt_pow_succ_log_self (by decide : 1<2) (2*H)
    change 2*H < 2^a at t
    omega
  have cb : 64*(nb+1) ≤ 2^b := Nat.le_pow_clog (by decide) _
  have room : 128*(nb+1)*H ≤ 2^m := by
    calc
      _ = (H*(64*(nb+1)))*2 := by ring
      _ ≤ (2^a*2^b)*2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul ch cb)
      _ = 2^m := by rw [show m=a+b+1 by rfl,pow_succ,pow_add]
  have base : 2^m * 2^(2*m) ≤ 3^(2*m) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  calc
    _ ≤ 2^m*2^k := Nat.mul_le_mul_right _ room
    _ = (2^m*2^(2*m))*2^(k-2*m) := by
      conv_rhs => rw [mul_assoc, ← pow_add, Nat.add_sub_of_le c]
    _ ≤ 3^(2*m)*3^(k-2*m) := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide) _)
    _ = 3^k := by rw [← pow_add, Nat.add_sub_of_le c]

theorem field_miss (nb d H count all : ℕ) (hd : 0 < d)
    (union : 3^(printedCount nb d H)*count ≤ H*2^(printedCount nb d H)*all) :
    128*(nb+1)*count ≤ all := by
  let k := printedCount nb d H
  have h := Nat.mul_le_mul_left (128*(nb+1)) union
  have room := printed_count_room nb d H hd
  change 128*(nb+1)*H*2^k ≤ 3^k at room
  have hp : 0 < 3^k := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hp
  calc
    _ = (128*(nb+1))*(3^k*count) := by ring
    _ ≤ (128*(nb+1))*(H*2^k*all) := h
    _ = (128*(nb+1)*H*2^k)*all := by ring
    _ ≤ 3^k*all := Nat.mul_le_mul_right _ room

end NativeProbeTupleBudget
