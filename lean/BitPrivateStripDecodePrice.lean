module

public import BitPrivateRawPrice
public import BitPrivateStripFloorPrice

@[expose] public section

/-! The reached decoder accumulates the actual floor-sum debit as it
searches. The first comparison charges rejected dyadic padding too. -/
namespace BitPrivateStripDecodePrice

open SmallFactorStreamedTrials (Input transform digitInput)
open BitPrivateStripFloorPrice (prefixMeter prefix_value prefix_bound)
set_option maxHeartbeats 1200000

def seek (count : ℕ → ℕ × ℕ) (rank : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,1)
  | fuel+1, lo, hi =>
    if hi ≤ lo+1 then (lo,1) else
      let mid := (lo+hi)/2
      let here := count mid
      let next := if rank < here.1 then seek count rank fuel lo mid else seek count rank fuel mid hi
      (next.1,here.2+next.2+2)

theorem seek_value (count : ℕ → ℕ × ℕ) (rank fuel lo hi : ℕ) :
    (seek count rank fuel lo hi).1 = PhysicalPrefixRank.seek (fun n => (count n).1) rank fuel lo hi := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ fuel ih =>
    by_cases close : hi ≤ lo+1
    · simp only [seek, PhysicalPrefixRank.seek, if_pos close]
    · by_cases left : rank < (count ((lo+hi)/2)).1
      · simp only [seek, PhysicalPrefixRank.seek, if_neg close, if_pos left, ih]
      · simp only [seek, PhysicalPrefixRank.seek, if_neg close, if_neg left, ih]

theorem seek_bound (count : ℕ → ℕ × ℕ) (price rank fuel lo hi : ℕ)
    (well : ∀ j, (count j).2 ≤ price) :
    (seek count rank fuel lo hi).2 ≤ fuel*(price+2)+1 := by
  induction fuel generalizing lo hi with
  | zero => simp only [seek, Nat.zero_mul, Nat.zero_add, le_refl]
  | succ fuel ih =>
    have localCost := well ((lo+hi)/2)
    by_cases close : hi ≤ lo+1
    · simp only [seek, if_pos close]
      exact Nat.le_add_left _ _
    · simp only [seek, if_neg close, Nat.succ_mul]
      split
      · have earlier := ih lo ((lo+hi)/2)
        omega
      · have earlier := ih ((lo+hi)/2) hi
        omega

def decode (q M V Q r s rank : ℕ) : Option (ℕ × ℕ) × ℕ :=
  let count := prefixMeter q M V Q r s
  let len := PhysicalStripPrefix.length V
  let full := count len
  if rank < full.1 then
    let choice := seek count rank len.size 0 len
    let before := count choice.1
    let b := PhysicalStripPrefix.start V+choice.1
    let z := PhysicalStripFibres.left q M V Q r s b+((rank-before.1:ℕ):ℤ)
    (some (PhysicalStripFibres.encode q s b z),full.2+choice.2+before.2+1)
  else (none,full.2+1)

theorem decode_value (q M V Q r s rank : ℕ) :
    (decode q M V Q r s rank).1 = PhysicalStripRank.decode q M V Q r s rank := by
  by_cases present : rank < PhysicalStripPrefix.count q M V Q r s (PhysicalStripPrefix.length V)
  · simp only [decode, PhysicalStripRank.decode, PhysicalStripRank.point, PhysicalStripRank.address,
      seek_value, prefix_value, if_pos present]
  · simp only [decode, PhysicalStripRank.decode, prefix_value, if_neg present]

def debitLimit (q V Q : ℕ) : ℕ :=
  ((PhysicalStripPrefix.length V).size+2)*(8*(Q*q).size+13)+2

theorem decode_bound (q M V Q r s rank : ℕ) :
    (decode q M V Q r s rank).2 ≤ debitLimit q V Q := by
  let price := 8*(Q*q).size+11
  let len := PhysicalStripPrefix.length V
  have upfront : (prefixMeter q M V Q r s len).2 ≤ price := prefix_bound _ _ _ _ _ _ _
  have selected := seek_bound (prefixMeter q M V Q r s) price rank len.size 0 len (prefix_bound q M V Q r s)
  have final : (prefixMeter q M V Q r s (seek (prefixMeter q M V Q r s) rank len.size 0 len).1).2 ≤ price :=
    prefix_bound _ _ _ _ _ _ _
  unfold decode debitLimit
  dsimp only
  change ((if rank < (prefixMeter q M V Q r s len).1 then _ else _) : Option (ℕ × ℕ) × ℕ).2 ≤
    (len.size+2)*(price+2)+2
  rw [Nat.add_mul]
  split <;> dsimp only [Prod.snd, len, price] at upfront selected final ⊢ <;> omega

def checked (q M V Q r s rank floorUnitPrice : ℕ) : Option ((ℕ × ℕ) × Bool) × ℕ :=
  let v := decode q M V Q r s rank
  let floorCost := floorUnitPrice*v.2
  match v.1 with
  | none => (none,floorCost)
  | some p =>
    let raw := BitPrivateRawPrice.decideRaw p
    (some (p,raw.1),floorCost+raw.2)

theorem checked_value (q M V Q r s rank floorUnitPrice : ℕ) :
    (checked q M V Q r s rank floorUnitPrice).1 =
      (PhysicalStripRank.decode q M V Q r s rank).map (fun p => (p,BitPrivatePointInput.rawTest p)) := by
  simp only [checked, decode_value]
  cases PhysicalStripRank.decode q M V Q r s rank
  · rfl
  · simp only [Option.map, BitPrivateRawPrice.raw_value]

theorem checked_bound (q M V Q r s rank floorUnitPrice : ℕ) (v : ℕ × ℕ)
    (hit : PhysicalStripRank.decode q M V Q r s rank = some v) :
    (checked q M V Q r s rank floorUnitPrice).2 ≤
      floorUnitPrice*debitLimit q V Q +
        (NativePrimeInstructionClock.bitClock NativeLiteralPrimeTest.constant v.2 +
          BitPrivateRawPrice.gcdClock v.1 v.2) := by
  simp only [checked, decode_value, hit]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (decode_bound q M V Q r s rank))
    (BitPrivateRawPrice.raw_within v)

end BitPrivateStripDecodePrice

set_option linter.hashCommand false in
#print axioms BitPrivateStripDecodePrice.decode_bound
