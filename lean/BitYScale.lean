module

public import BitYGuard
public import BitNumericalSetupCursor
import all BitSeedSelection

@[expose] public section

namespace BitYSeed
open BitXCode BitYFeasible BitSeedSelection.IntegerSchedule BitNumericalSetupCursor
open private BitSeedSelection.IntegerSchedule.auxiliaryDigit_eq
  BitSeedSelection.IntegerSchedule.auxiliaryBase_lt from BitSeedSelection
set_option maxHeartbeats 2600000

theorem beta_bound (k N : ℕ) : beta k N ≤ 2*mainTime N := by
  have hd := (BitSeedSelection.IntegerSchedule.auxiliaryDigit_eq k).trans_lt (BitSeedSelection.IntegerSchedule.auxiliaryBase_lt k)
  have hp : (0:ℚ) < baseDenominator k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hd)
  have h : (auxiliaryDigit k:ℚ) / baseDenominator k ≤ 1 := by
    rw [div_le_iff₀ hp,one_mul]
    exact_mod_cast hd.le
  have b := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℚ) (mainTime N))
  apply Nat.ceil_le.mpr
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) (mainTime N)]

theorem beta_eq_int (k N : ℕ) :
    (auxiliaryDigit k*mainTime N*100+baseDenominator k*83-1)/(baseDenominator k*83) =
      beta k N := by
  have d : 0 < baseDenominator k := Nat.pow_pos (by decide)
  rw [BitYParameters.rounded _ _ (by positivity)]
  unfold beta
  congr 1
  push_cast
  field_simp

variable {S : Type} {e : S → T} {w n k : S → ℕ}

theorem betaCost (hk : Bounded e w k) (hn : Num e w n) :
    Bounded e w (fun s => beta (k s) (n s)) := by
  have a := ((digit hk.num hk.small).mul (time hn).num).mul (.const 100)
  have b := (denominator hk.num hk.small).mul (.const 83)
  exact ⟨((((a.add b).sub (.const 1)).div b).eq fun _ => beta_eq_int _ _),
    ((Small.const 2).mul (time hn).small).mono fun _ => beta_bound _ _⟩

theorem mainScaleCost (hk : Bounded e w k) (hn : Num e w n) :
    Num e w (fun s => mainScale (k s) (n s)) := by
  have x := (Bounded.const 5001).mul (top hn)
  have y := (Bounded.const 5099).mul (betaCost hk hn)
  have z := (((x.add y).add (.const 9999)).div (.const 10000)).power
  exact (z.power 2).mul (hn.size.power 10)

theorem auxScaleCost (hn : Num e w n) : Num e w (fun s => auxScale (n s)) := by
  apply Bounded.power
  refine ⟨root hn.size,(hn.width.add (.const 1)).mono ?_⟩
  intro s
  have h := Nat.sqrt_le_self (n s).size
  unfold ceilSqrt
  split <;> omega

end BitYSeed
set_option linter.hashCommand false in
#print axioms BitYSeed.mainScaleCost
