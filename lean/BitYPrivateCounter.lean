module

public import BitYPrivateDrawLimits
public import BitYScale
import all BitSeedSelection

@[expose] public section

/-! Compute each of the six numerical counters with integer arithmetic.
The rational denominator is binary data and only the rounded exponent
must be polynomial as a numerical value. -/
noncomputable section
namespace BitYPrivate

open BitXCode BitYCost BitYFeasible
open BitYSeed (Bounded)
open BitSeedSelection.IntegerSchedule (auxiliaryDigit baseDenominator mainTime)
open private BitSeedSelection.IntegerSchedule.auxiliaryDigit_eq
  BitSeedSelection.IntegerSchedule.auxiliaryBase_lt from BitSeedSelection

set_option maxRecDepth 12000
set_option maxHeartbeats 3300000

structure CounterArgs where
  k : ℕ
  N : ℕ
  slot : Fin 6

def CounterArgs.input (s : CounterArgs) := T.pair (.pair (num s.k) (num s.N)) (num s.slot.val)
def CounterArgs.width (s : CounterArgs) := s.k+s.N.size

def reserveDen (k : ℕ) : ℕ := 2*(2^k)^2

def counterNumerator (k : ℕ) (j : Fin 6) : ℕ :=
  6875*(auxiliaryDigit k*reserveDen k+baseDenominator k)+1077*(5-j.val)*(baseDenominator k*reserveDen k)

def counterDenominator (k : ℕ) : ℕ := 6875*(baseDenominator k*reserveDen k)*83

def counterExponent (s : CounterArgs) : ℕ :=
  ⌈(BitPrivateNumberSchedule.baseRat s.k+BitPrivateNumberSchedule.reserve s.k/2+
    (5-(s.slot.val:ℚ))*(1077/6875))*mainTime s.N/(83/100)⌉₊

private theorem baseDen_pos (k : ℕ) : 0<baseDenominator k := Nat.pow_pos (by decide)
private theorem reserveDen_pos (k : ℕ) : 0<reserveDen k := by unfold reserveDen; positivity
private theorem counterDen_pos (k : ℕ) : 0<counterDenominator k := by
  unfold counterDenominator
  exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (baseDen_pos k) (reserveDen_pos k))) (by decide)

private theorem reserve_div (k : ℕ) : BitPrivateNumberSchedule.reserve k/2 = 1/(reserveDen k:ℚ) := by
  unfold BitPrivateNumberSchedule.reserve LateInternalCounterQuotas.reserveQ reserveDen
  push_cast
  have hp : ((2:ℚ)^k)≠0 := (pow_pos (by decide) _).ne'
  field_simp

theorem counter_exp_eq (s : CounterArgs) :
    (counterNumerator s.k s.slot*100*mainTime s.N+counterDenominator s.k-1)/counterDenominator s.k =
      counterExponent s := by
  rw [BitYParameters.rounded _ _ (counterDen_pos s.k)]
  unfold counterExponent
  congr 1
  rw [reserve_div]
  unfold counterNumerator counterDenominator BitPrivateNumberSchedule.baseRat
  have fit : s.slot.val≤5 := by have := s.slot.isLt; omega
  push_cast [Nat.cast_sub fit]
  have hd : (baseDenominator s.k:ℚ)≠0 := (Nat.cast_pos.mpr (baseDen_pos s.k)).ne'
  have hr : (reserveDen s.k:ℚ)≠0 := (Nat.cast_pos.mpr (reserveDen_pos s.k)).ne'
  field_simp

theorem counter_exp_le (s : CounterArgs) : counterExponent s≤4*mainTime s.N := by
  have digit := (BitSeedSelection.IntegerSchedule.auxiliaryDigit_eq s.k).trans_lt
    (BitSeedSelection.IntegerSchedule.auxiliaryBase_lt s.k)
  have bp : (0:ℚ)<baseDenominator s.k := Nat.cast_pos.mpr (baseDen_pos s.k)
  have RP : (1:ℚ)≤reserveDen s.k := by have := reserveDen_pos s.k; exact_mod_cast (show 1≤reserveDen s.k by omega)
  have b : BitPrivateNumberSchedule.baseRat s.k≤1 := by
    unfold BitPrivateNumberSchedule.baseRat
    exact (div_le_one bp).mpr (by exact_mod_cast digit.le)
  have r : BitPrivateNumberSchedule.reserve s.k/2≤1 := by
    rw [reserve_div]
    exact (div_le_one (lt_of_lt_of_le (by decide) RP)).mpr RP
  have next : (5-(s.slot.val:ℚ))*(1077/6875)≤5*(1077/6875) := by
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    have nz : (0:ℚ)≤s.slot.val := Nat.cast_nonneg _
    linarith only [nz]
  apply Nat.ceil_le.mpr
  push_cast
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<83/100)).mpr
  have c := mul_le_mul_of_nonneg_right (add_le_add (add_le_add b r) next) (Nat.cast_nonneg (α := ℚ) (mainTime s.N))
  have n : (0:ℚ)≤mainTime s.N := Nat.cast_nonneg _
  linarith only [c,n]

private theorem counterK : Bounded CounterArgs.input CounterArgs.width CounterArgs.k := by
  have fit : Small CounterArgs.width CounterArgs.k := Small.scale.mono (fun _ => Nat.le_add_right _ _)
  exact ⟨Num.of_small fit Fast.input.left.left,fit⟩

private theorem counterN : Num CounterArgs.input CounterArgs.width CounterArgs.N :=
  ⟨Small.scale.mono (fun _ => Nat.le_add_left _ _),Fast.input.left.right⟩

private theorem counterIndex : Num CounterArgs.input CounterArgs.width (fun s => s.slot.val) :=
  Num.of_small ((Small.const 5).mono (fun s => by have := s.slot.isLt; omega)) Fast.input.right

theorem counter_fast : Num CounterArgs.input CounterArgs.width
    (fun s => BitPrivateInitializedSlot.counter s.k s.N s.slot) := by
  let D := BitYSeed.denominator counterK.num counterK.small
  let E := (Num.const 2).mul (counterK.power.power 2)
  let A := BitYSeed.digit counterK.num counterK.small
  let g := ((Num.const 6875).mul ((A.mul E).add D)).add
    ((((Num.const 1077).mul ((Num.const 5).sub counterIndex))).mul (D.mul E))
  let den := ((Num.const 6875).mul (D.mul E)).mul (.const 83)
  let numerator := ((g.mul (.const 100)).mul (BitYSeed.time counterN).num)
  have exp : Bounded CounterArgs.input CounterArgs.width counterExponent :=
    ⟨(((numerator.add den).sub (.const 1)).div den).eq counter_exp_eq,
      ((Small.const 4).mul (BitYSeed.time counterN).small).mono counter_exp_le⟩
  exact exp.power

end BitYPrivate
