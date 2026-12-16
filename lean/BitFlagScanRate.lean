module

public import BitFlagScan

@[expose] public section

/-! Separate the quadratic page factor from the price of mounting the
reached rows. Only the address width in the unit tariff sees the row count. -/
namespace BitFlagScanRate
set_option autoImplicit false

def rate (A m n : ℕ) : ℕ :=
  let out := BitFlagEmitterProfile.outputCount n n
  let row := BitFlagAggregatePrice.rowCap A out n (BitFlagEmitterProfile.cap A n n n n)
  let address := (m + m*out).size
  (A+1)*(row+7+5) +
    (4096*(51+1)*(out+2)^2 + 12*(out+1))*BitMountKeyCode.unit (16*n+A+address+4)

private theorem factor (A m out row tariff pages : ℕ) (h : m ≤ pages) :
    (A+1)*(m*(row+7)+5) +
      (4096*(51+1)*(m+m*out+1+1)^2 + 12*(m+m*out+1))*tariff ≤
    ((A+1)*(row+7+5) +
      (4096*(51+1)*(out+2)^2 + 12*(out+1))*tariff)*(pages+1)^2 := by
  have grow : pages+1 ≤ (pages+1)^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have cells : m+m*out+1 ≤ (out+1)*(pages+1) := by
    calc
      _ ≤ pages+pages*out+1 := Nat.add_le_add_right
        (Nat.add_le_add h (Nat.mul_le_mul_right _ h)) _
      _ ≤ _ := by nlinarith
  have extra : m+m*out+1+1 ≤ (out+2)*(pages+1) := by
    calc
      _ ≤ (out+1)*(pages+1)+(pages+1) := Nat.add_le_add cells (by omega)
      _ = _ := by ring
  have rows : m*(row+7)+5 ≤ (row+7+5)*(pages+1)^2 := by
    rw [Nat.add_mul (row+7), Nat.mul_comm (row+7)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ((Nat.le_succ_of_le h).trans grow))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have linear := cells.trans (Nat.mul_le_mul_left _ grow)
  have square := Nat.pow_le_pow_left extra 2
  rw [mul_pow] at square
  calc
    _ ≤ (A+1)*((row+7+5)*(pages+1)^2) +
        (4096*(51+1)*((out+2)^2*(pages+1)^2) +
          12*((out+1)*(pages+1)^2))*tariff :=
      Nat.add_le_add (Nat.mul_le_mul_left _ rows)
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ square)
          (Nat.mul_le_mul_left _ linear)))
    _ = _ := by ring

theorem quadratic (A m n pages : ℕ) (h : m ≤ pages) :
    BitFlagScan.cap A m n ≤ rate A m n * (pages+1)^2 :=
  factor A m (BitFlagEmitterProfile.outputCount n n)
    (BitFlagAggregatePrice.rowCap A (BitFlagEmitterProfile.outputCount n n) n
      (BitFlagEmitterProfile.cap A n n n n))
    (BitMountKeyCode.unit (16*n+A+(m + m*BitFlagEmitterProfile.outputCount n n).size+4))
    pages h

end BitFlagScanRate
set_option linter.hashCommand false in
#print axioms BitFlagScanRate.quadratic
