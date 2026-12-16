module

public import NativePrimeInstructionClock
public import NativeLiteralPrimeTest

@[expose] public section

/-! Exact one-pass verifier and the deterministic prime-test price with
an explicit log-address factor. -/
namespace BitEpochCostPrimitive

def addressCost (a : ℕ) : ℕ := a.size+1

def readPrice (addresses : List ℕ) : ℕ := (addresses.map addressCost).sum

theorem read_price (addresses : List ℕ) (width : ℕ) (bounded : ∀a∈addresses,a<2^width) :
    readPrice addresses≤addresses.length*(width+1) := by
  induction addresses with
  | nil => simp only [readPrice,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_mul,le_refl]
  | cons a as ih =>
    have head : addressCost a≤width+1 :=
      Nat.add_le_add_right (Nat.size_le.mpr (bounded a (List.mem_cons_self))) 1
    have tail := ih (fun b mem=>bounded b (List.mem_cons_of_mem _ mem))
    simpa only [readPrice,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      using Nat.add_le_add head tail

def pushDigit (digit : Bool) (r : ℕ) : ℕ := 2*r+digit.toNat

def reduceDigit (d : ℕ) (digit : Bool) (r : ℕ) : ℕ :=
  let s := pushDigit digit r
  if d≤s then s-d else s

theorem digit_bound {d r : ℕ} (digit : Bool) (room : r<d) : pushDigit digit r<2*d := by
  have b : digit.toNat≤1 := by cases digit <;> decide
  unfold pushDigit
  omega

theorem digit_width {d r : ℕ} (digit : Bool) (room : r<d) : (pushDigit digit r).size≤d.size+1 := by
  apply Nat.size_le.mpr
  have cap := (digit_bound digit room).trans (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self d) (by decide : 0<2))
  simpa only [pow_succ,Nat.mul_comm] using cap

theorem digit_value {d r : ℕ} (digit : Bool) (room : r<d) :
    reduceDigit d digit r=pushDigit digit r % d := by
  have cap := digit_bound digit room
  by_cases ge : d≤pushDigit digit r
  · simp only [reduceDigit,if_pos ge]
    rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (show pushDigit digit r-d<d by omega)]
  · simp only [reduceDigit,if_neg ge,Nat.mod_eq_of_lt (Nat.lt_of_not_ge ge)]

private theorem mod_push (d r : ℕ) (digit : Bool) : pushDigit digit (r%d)%d=pushDigit digit r%d := by
  have put : pushDigit digit r = pushDigit digit (r%d)+d*(2*(r/d)) := by
    calc
      _ = 2*(r%d+d*(r/d))+digit.toNat := by simp only [pushDigit,Nat.mod_add_div]
      _ = _ := by unfold pushDigit; ring
  rw [put,Nat.add_mul_mod_self_left]

def valueFrom : List Bool→ℕ→ℕ
  | [],r=>r
  | b::bs,r=>valueFrom bs (pushDigit b r)

def scanRemainder (d : ℕ) : List Bool→ℕ→ℕ
  | [],r=>r
  | b::bs,r=>scanRemainder d bs (reduceDigit d b r)

theorem remainder_value {d : ℕ} (positive : 0<d) (xs : List Bool) (r : ℕ) :
    scanRemainder d xs (r%d)=valueFrom xs r % d := by
  induction xs generalizing r with
  | nil => rfl
  | cons b bs ih =>
    rw [scanRemainder,valueFrom,digit_value b (Nat.mod_lt r positive),mod_push]
    exact ih (pushDigit b r)

def verified (xs : List Bool) (d : ℕ) : Bool :=
  if 1<d ∧ d<valueFrom xs 0 then decide (scanRemainder d xs 0=0) else false

theorem verified_iff (xs : List Bool) (d : ℕ) :
    verified xs d=true ↔ 1<d ∧ d<valueFrom xs 0 ∧ d∣valueFrom xs 0 := by
  by_cases room : 1<d ∧ d<valueFrom xs 0
  · have hit := remainder_value (show 0<d by omega) xs 0
    rw [Nat.zero_mod] at hit
    simp only [verified,if_pos room,hit,decide_eq_true_eq,←Nat.dvd_iff_mod_eq_zero,room.1,room.2,true_and,if_true]
  · simp only [verified,if_neg room,Bool.false_eq_true,false_iff]
    exact fun c=>room ⟨c.1,c.2.1⟩

def primePrice (C n addressWidth : ℕ) : ℕ :=
  NativePrimeInstructionClock.bitClock C n * (addressWidth+1)

theorem prime_result (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (n : ℕ) :
    (NativePrimeInstructionClock.meteredTest NativeLiteralPrimeTest.constant n).1=true ↔ n.Prime := by
  rw [NativePrimeInstructionClock.test_value]
  exact NativeLiteralPrimeTest.correct rh grh n

theorem prime_price (C n addressWidth : ℕ) :
    primePrice C n addressWidth≤128*(C+1)*(8+C.size)^2*(n.size+1)^8*(addressWidth+1) :=
  Nat.mul_le_mul_right _ (NativePrimeInstructionClock.bitClock_bound C n)

end BitEpochCostPrimitive

set_option linter.hashCommand false in
#print axioms BitEpochCostPrimitive.verified_iff
set_option linter.hashCommand false in
#print axioms BitEpochCostPrimitive.prime_result
set_option linter.hashCommand false in
#print axioms BitEpochCostPrimitive.prime_price
