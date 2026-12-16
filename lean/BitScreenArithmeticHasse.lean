module

public import FastEllipticSchedule
public import SmallFactorPreparation
public import GuardedEllipticStages

@[expose] public section

/-! Astra 6.2. The actual elliptic scan range and Hasse cap have bounded binary width. -/
namespace BitScreenArithmetic
set_option maxHeartbeats 200000
set_option maxRecDepth 2000

theorem upper_size (y : ℕ) : (GuardedEllipticStages.upper y).size≤y.size+3 := by
  have small := Nat.lt_size_self y
  have root := Nat.sqrt_le_self (4*y)
  apply Nat.size_le.mpr
  rw [pow_add]
  change GuardedEllipticStages.upper y<2^y.size*8
  unfold GuardedEllipticStages.upper
  omega

private theorem sqrt_search (a : ℕ) : ∀fuel lo : ℕ,lo≤Nat.sqrt a → Nat.sqrt a<lo+2^fuel →
    SmallFactorPreparation.rootSearch a 2 fuel lo=Nat.sqrt a := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo low high
    simp only [SmallFactorPreparation.rootSearch,pow_zero] at high ⊢
    omega
  | succ fuel ih =>
    intro lo low high
    have test : (lo+2^fuel)^2≤a ↔ lo+2^fuel≤Nat.sqrt a := by
      rw [pow_two]
      exact Nat.le_sqrt.symm
    rw [SmallFactorPreparation.rootSearch]
    rw [pow_succ] at high
    by_cases inside : lo+2^fuel≤Nat.sqrt a
    · rw [if_pos (test.mpr inside)]
      exact ih (lo+2^fuel) inside (by omega)
    · rw [if_neg (fun h=>inside (test.mp h))]
      exact ih lo low (by omega)

def upperNative (y : ℕ) : ℕ :=
  y+1+SmallFactorPreparation.rootSearch (4*y) 2 (4*y).size 0

/-- The Hasse cap can be prepared with the same bounded integer prefix
search used by the perfect-power check. A cached cap and a cold cap give
the same exponent at every stage. -/
theorem upper_native (y : ℕ) : upperNative y=GuardedEllipticStages.upper y := by
  unfold upperNative GuardedEllipticStages.upper
  rw [sqrt_search _ _ _ (Nat.zero_le _) (by
    simpa only [Nat.zero_add] using (Nat.sqrt_le_self (4*y)).trans_lt (Nat.lt_size_self (4*y)))]

theorem fast_range_size (y : ℕ) : (FastEllipticSchedule.width y).size≤y.size+1 := by
  have size : y.size.size≤y.size := Nat.size_le.mpr (Nat.lt_two_pow_self (n := _))
  have width : GuardedCantorRecognition.cutoffBits y≤y.size := by
    rw [GuardedCantorRecognition.cutoffBitsExact]
    apply Nat.ceil_le.mpr
    apply (Real.sqrt_le_iff).mpr
    refine ⟨Nat.cast_nonneg _,?_⟩
    exact_mod_cast (show y.size*y.size.size≤y.size^2 from (Nat.mul_le_mul_left _ size).trans_eq (pow_two _).symm)
  let c := GuardedCantorRecognition.cutoffBits y
  have rounded : SmallPart.ceilDiv (7071*c) 10000≤c := by
    apply Nat.lt_succ_iff.mp
    unfold SmallPart.ceilDiv
    exact (Nat.div_lt_iff_lt_mul (by decide : 0<10000)).mpr (by omega)
  unfold FastEllipticSchedule.width
  rw [Nat.size_pow]
  exact Nat.add_le_add_right (rounded.trans width) 1

end BitScreenArithmetic
