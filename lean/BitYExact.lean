module

public import BitYParameters
public import BitYDyadic
public import BitYCutoff

@[expose] public section

/-! Exact integer construction of both physical allowances. The
ceiling is evaluated by a single division with a positive divisor. -/
namespace BitYParameters
open BitYFeasible BitXCode LatePrivateCutoffs BitYCutoff
open LateAuxiliarySchedule (denominator)
open FifthWindowCase (timeBits)
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

theorem rounded (x y : ℕ) (pos : 0 < y) : (x+y-1)/y = ⌈(x:ℚ)/y⌉₊ := by
  have eq (n : ℕ) : (x+y-1)/y ≤ n ↔ ⌈(x:ℚ)/y⌉₊ ≤ n := by
    rw [Nat.ceil_le,div_le_iff₀ (Nat.cast_pos.mpr pos),← Nat.cast_mul,Nat.cast_le,
      ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]
    omega
  exact Nat.le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

def top (k t : ℕ) :=
  let a := digit k
  let b := denominator k
  let E := 2^k
  t*(2*a*E^3 + b*E^2 + 3*b*E + 6*a) + b*E^2

def bottom (k t : ℕ) := t*denominator k*(2^k)^3*83

noncomputable def power (k t N : ℕ) :=
  (top k t * 100 * timeBits N + bottom k t - 1) / bottom k t

theorem power_eq (k t N : ℕ) (ht : 0 < t) :
    power k t N = ⌈(pivotQ k + eQ k/t) * (timeBits N:ℚ)/(83/100)⌉₊ := by
  have pos : 0 < denominator k := by unfold denominator; positivity
  rw [power,rounded _ _ (by unfold bottom; positivity)]
  congr 1
  simp only [top,bottom,pivotQ,baseQ,zetaQ,eQ]
  push_cast
  have a : (denominator k:ℚ) ≠ 0 := by positivity
  have b : (t:ℚ) ≠ 0 := by positivity
  field_simp
  ring

theorem pivot_bound (k : ℕ) : pivotQ k ≤ 12 := by
  have dp : 0 < (denominator k:ℚ) := by unfold denominator; positivity
  have aa : 0 ≤ baseQ k := by unfold baseQ; positivity
  have ab : baseQ k ≤ 1 := by
    rw [baseQ,div_le_iff₀ dp,one_mul]
    exact_mod_cast (digit_bound k (3*k+1)).le
  have ep : 0 ≤ eQ k := by unfold eQ; positivity
  have es : eQ k ≤ 1 := by
    unfold eQ
    exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ (2:ℕ)^k from Nat.pow_pos (by decide))) (by positivity)
  have e2 : (eQ k)^2 ≤ 1 := pow_le_one₀ ep es
  have e3 : baseQ k*(eQ k)^3 ≤ 1 := (mul_le_of_le_one_left (by positivity) ab).trans (pow_le_one₀ ep es)
  change baseQ k + (baseQ k + eQ k) + 3*(eQ k)^2 + 6*baseQ k*(eQ k)^3 ≤ 12
  linarith

theorem power_le (k t N : ℕ) (ht : 0 < t) : power k t N ≤ 16*timeBits N := by
  have ep : eQ k ≤ 1 := by
    unfold eQ
    exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ (2:ℕ)^k from Nat.pow_pos (by decide))) (by positivity)
  have et : eQ k / t ≤ 1 :=
    div_le_one_of_le₀ (ep.trans (by exact_mod_cast (show 1 ≤ t from ht))) (by positivity)
  rw [power_eq _ _ _ ht,Nat.ceil_le]
  push_cast
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<83/100)).mpr
  have z := mul_le_mul_of_nonneg_right (add_le_add (pivot_bound k) et)
    (Nat.cast_nonneg (α:=ℚ) (timeBits N))
  linarith [Nat.cast_nonneg (α:=ℚ) (timeBits N)]

end BitYParameters
#print axioms BitYParameters.power_eq
#print axioms BitYParameters.power_le
