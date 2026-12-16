module

public import BitTapeRecord

@[expose] public section

/-! The fixed-width binary counter drops the final carry. This agrees
with taking the low bits of the next natural number, including width zero. -/
namespace BitTape.Zero

def bump (carry : Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (b != carry) :: bump (b && carry) bs

private theorem digits_half (n d w : ℕ) : digits n (d+1) w = digits (n/2) d w := by
  induction w generalizing d with
  | zero => rfl
  | succ w ih => simp only [digits, Nat.testBit_add_one, ih (d+1)]

private theorem low_succ (n w : ℕ) : low n (w+1) = n.testBit 0 :: low (n/2) w := by
  simp only [low, digits, digits_half]

private theorem carry_head (n : ℕ) (c : Bool) :
    (n+c.toNat).testBit 0 = (n.testBit 0 != c) := by
  cases c with
  | false => simp
  | true =>
    by_cases h : n % 2 = 1
    · have p : (n+1) % 2 ≠ 1 := by omega
      simp [Nat.testBit_zero,h,p]
    · have p : (n+1) % 2 = 1 := by omega
      simp [Nat.testBit_zero,h,p]

private theorem carry_half (n : ℕ) (c : Bool) :
    (n+c.toNat)/2 = n/2+(n.testBit 0 && c).toNat := by
  cases c with
  | false => simp
  | true =>
    by_cases h : n % 2 = 1
    · simp [Nat.testBit_zero,h]; omega
    · simp [Nat.testBit_zero,h]; omega

theorem bump_low (n w : ℕ) (c : Bool) : bump c (low n w) = low (n+c.toNat) w := by
  induction w generalizing n c with
  | zero => rfl
  | succ w ih => rw [low_succ, low_succ, bump, carry_head, carry_half, ih]

theorem low_zero (w : ℕ) : low 0 w = List.replicate w false := by
  induction w with
  | zero => rfl
  | succ w ih => simp [low_succ, ih, List.replicate_succ]

end BitTape.Zero
