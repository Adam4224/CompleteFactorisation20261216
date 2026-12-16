module

public import BitPrivatePointInput
public import BitPrivateRankInput
public import NativePrimeInstructionClock

@[expose] public section

/-! Arithmetic and work at the first actual raw branches. A padded rank
returns before any report/prime test. A composite denominator returns
before the coprimality Euclidean loop. -/
namespace BitPrivateRawPrice

open NativePrimeInstructionClock (gcdMeter gcd_value gcd_count meteredTest test_value bitClock bitClock_bound)
set_option maxHeartbeats 1150000

def seek (count : ℕ → ℕ) (rank : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then (lo,0) else
      let mid := (lo+hi)/2
      let next := if rank < count mid then seek count rank fuel lo mid else seek count rank fuel mid hi
      (next.1,next.2+1)

theorem seek_value (count : ℕ → ℕ) (rank fuel lo hi : ℕ) :
    (seek count rank fuel lo hi).1 = PhysicalPrefixRank.seek count rank fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases fit : hi ≤ lo+1
    · simp only [seek, PhysicalPrefixRank.seek, if_pos fit]
    · by_cases low : rank < count ((lo+hi)/2)
      · simp only [seek, PhysicalPrefixRank.seek, if_neg fit, if_pos low, ih]
      · simp only [seek, PhysicalPrefixRank.seek, if_neg fit, if_neg low, ih]

theorem seek_queries (count : ℕ → ℕ) (rank fuel lo hi : ℕ) :
    (seek count rank fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases fit : hi ≤ lo+1
    · simp only [seek, if_pos fit, Nat.zero_le]
    · by_cases low : rank < count ((lo+hi)/2)
      · simpa only [seek, if_neg fit, if_pos low] using Nat.add_le_add_right (ih lo ((lo+hi)/2)) 1
      · simpa only [seek, if_neg fit, if_neg low] using Nat.add_le_add_right (ih ((lo+hi)/2) hi) 1

def decode (q M V Q r s rank : ℕ) : Option (ℕ × ℕ) × ℕ :=
  let count := PhysicalStripPrefix.count q M V Q r s
  let len := PhysicalStripPrefix.length V
  if rank < count len then
    let j := seek count rank len.size 0 len
    let b := PhysicalStripPrefix.start V + j.1
    let z := PhysicalStripFibres.left q M V Q r s b + ((rank-count j.1 : ℕ) : ℤ)
    (some (PhysicalStripFibres.encode q s b z),2+j.2)
  else (none,1)

theorem decode_value (q M V Q r s rank : ℕ) :
    (decode q M V Q r s rank).1 = PhysicalStripRank.decode q M V Q r s rank := by
  by_cases fit : rank < PhysicalStripPrefix.count q M V Q r s (PhysicalStripPrefix.length V)
  · simp only [decode, PhysicalStripRank.decode, PhysicalStripRank.point, PhysicalStripRank.address,
      if_pos fit, seek_value]
  · simp only [decode, PhysicalStripRank.decode, if_neg fit]

theorem decode_queries (q M V Q r s rank : ℕ) :
    (decode q M V Q r s rank).2 ≤ 2+(PhysicalStripPrefix.length V).size := by
  unfold decode
  dsimp only
  split
  · exact Nat.add_le_add_left (seek_queries _ _ _ _ _) _
  · omega

def gcdClock (a b : ℕ) : ℕ := 8*(gcdMeter a b).2 * (a.size + b.size + 2)^2

def decideRaw (v : ℕ × ℕ) : Bool × ℕ :=
  let prime := meteredTest NativeLiteralPrimeTest.constant v.2
  let price := prime.2 * (8*(v.2.size+1)+NativeLiteralPrimeTest.constant.size)^2
  if prime.1 then
    (decide ((gcdMeter v.1 v.2).1 = 1), price+gcdClock v.1 v.2)
  else (false,price)

theorem raw_value (v : ℕ × ℕ) : (decideRaw v).1 = BitPrivatePointInput.rawTest v := by
  unfold decideRaw BitPrivatePointInput.rawTest NativeLiteralPrimeTest.test
  dsimp only
  rw [test_value, gcd_value]
  change (if NativeEulerJacobi.test NativeLiteralPrimeTest.constant v.2 then
      (decide (v.1.gcd v.2 = 1), _ + gcdClock v.1 v.2) else (false,_)).1 = _
  cases NativeEulerJacobi.test NativeLiteralPrimeTest.constant v.2 <;> rfl

theorem raw_within (v : ℕ × ℕ) : (decideRaw v).2 ≤
    bitClock NativeLiteralPrimeTest.constant v.2 + gcdClock v.1 v.2 := by
  unfold decideRaw bitClock
  dsimp only
  split
  · exact le_rfl
  · exact Nat.le_add_right _ _

theorem raw_composite (v : ℕ × ℕ)
    (miss : NativeLiteralPrimeTest.test v.2 = false) :
    decideRaw v = (false,bitClock NativeLiteralPrimeTest.constant v.2) := by
  unfold decideRaw bitClock
  dsimp only
  rw [test_value]
  change (if NativeLiteralPrimeTest.test v.2 then _ else _) = _
  rw [miss]
  rfl

def prepare (q M V Q r s rank prefixPrice : ℕ) : Option ((ℕ × ℕ) × Bool) × ℕ :=
  let decoded := decode q M V Q r s rank
  let debit := prefixPrice * decoded.2
  match decoded.1 with
  | none => (none,debit)
  | some v =>
    let raw := decideRaw v
    (some (v,raw.1),debit+raw.2)

theorem prepare_value (q M V Q r s rank prefixPrice : ℕ) :
    (prepare q M V Q r s rank prefixPrice).1 =
      (PhysicalStripRank.decode q M V Q r s rank).map (fun v => (v,BitPrivatePointInput.rawTest v)) := by
  unfold prepare
  dsimp only
  rw [decode_value]
  cases PhysicalStripRank.decode q M V Q r s rank
  · rfl
  · simp only [Option.map, raw_value]

theorem padding_debit (q M V Q r s rank prefixPrice : ℕ)
    (miss : PhysicalStripPrefix.count q M V Q r s (PhysicalStripPrefix.length V) ≤ rank) :
    prepare q M V Q r s rank prefixPrice = (none,prefixPrice) := by
  simp only [prepare, decode, if_neg (Nat.not_lt.mpr miss), Nat.mul_one]

theorem checked_debit (q M V Q r s rank prefixPrice : ℕ) (v : ℕ × ℕ)
    ( hit : PhysicalStripRank.decode q M V Q r s rank = some v) :
    (prepare q M V Q r s rank prefixPrice).2 ≤
      prefixPrice*(2+(PhysicalStripPrefix.length V).size) +
        (bitClock NativeLiteralPrimeTest.constant v.2+gcdClock v.1 v.2) := by
  unfold prepare
  dsimp only
  rw [decode_value, hit]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (decode_queries _ _ _ _ _ _ _)) (raw_within v)

end BitPrivateRawPrice

set_option linter.hashCommand false in
#print axioms BitPrivateRawPrice.prepare_value
set_option linter.hashCommand false in
#print axioms BitPrivateRawPrice.checked_debit
