module

public import BitPrivateBudgetedRank

@[expose] public section

/-! A fixed width quotation suffices for the actual reached-strip parser.
The count itself is evaluated only after its debit is reserved. -/
namespace BitPrivateBoundedFront

open KalaiExactCoin (Word value readWord)
open BitPrivateBudgetedRank (Strip Charges State Result width quotes step)
open FifthIncoming (fieldPrimes offsets)
open SmallFactorStreamedTrials (Input ret transform thenRead digitInput)
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

def digits (s : Strip) : ℕ :=
  ((BitPrivateStripFloorPrice.prefixMeter s.q s.M s.V s.Q s.r s.slope
    (PhysicalStripPrefix.length s.V)).1-1).size

def capacity (s : Strip) : ℕ := 2*s.V.size

def allowance (s : Strip) : ℕ :=
  let c := quotes s
  c.count+1+capacity s*(c.digit+1)+(c.locate+1)+(c.guard+1)

def direct (s : Strip) (budget : ℕ) : Input Result :=
  BitPrivateBudgetedRank.output s (quotes s) (1+(capacity s+2)) budget

theorem cap {q M V Q r : ℕ} (s : ZMod q)
    (qp : 0 < q) (hq : Q ∈ fieldPrimes M) (hr : r ∈ offsets M)
    (fit : PhysicalStripFibres.low M V ≤ PhysicalStripFibres.high M V) :
    digits ⟨q,M,V,Q,r,s.val⟩ ≤ capacity ⟨q,M,V,Q,r,s.val⟩ := by
  have sub : FifthChildRationalPopulation.rawBox q M V Q r s ⊆
      (Finset.range (V+1)) ×ˢ (Finset.range (V+1)) := by
    intro p hp
    obtain ⟨lo, hi⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have p1 := Finset.mem_range.mp lo
    have p2 := (Finset.mem_Ioc.mp hi).2
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have count := Finset.card_le_card sub
  simp only [Finset.card_product,Finset.card_range] at count
  have short : V+1 ≤ 2^V.size := Nat.succ_le_of_lt (Nat.lt_size_self V)
  have slots : (V+1)*(V+1) ≤ 2^(2*V.size) := by
    rw [Nat.mul_comm 2, pow_mul, pow_two]
    exact Nat.mul_le_mul short short
  unfold digits capacity
  simp only [BitPrivateStripFloorPrice.prefix_value, PhysicalStripRank.fullCount s qp hq hr fit]
  apply Nat.size_le.mpr
  by_cases zero : (FifthChildRationalPopulation.rawBox q M V Q r s).card = 0
  · rw [zero,Nat.zero_sub]
    exact Nat.pow_pos (by decide)
  · have upper := count.trans slots
    omega

private theorem short_rank (s : Strip) (c : Charges) (k acc : ℕ) (bits : List Bool)
    (short : readWord k bits = none) (fuel budget : ℕ) :
    (BitLazyPrivateClock.run (step s c) fuel budget (.rank k acc) bits).result = none := by
  induction k generalizing acc bits fuel budget with
  | zero => simp [readWord] at short
  | succ k ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      by_cases fits : c.digit+1 ≤ budget
      · cases bits with
        | nil => simp only [BitLazyPrivateClock.run, step, if_pos fits]
        | cons b tail =>
          have next : readWord k tail = none := by
            cases h : readWord k tail with
            | none => rfl
            | some p => simp [readWord,h] at short
          simpa only [BitLazyPrivateClock.run,step, if_pos fits] using
            ih (2*acc+(if b then 1 else 0)) tail next fuel (budget-(c.digit+1))
      · simp only [BitLazyPrivateClock.run, step, if_neg fits]

theorem direct_eq (s : Strip) (budget : ℕ) (enough : allowance s ≤ budget) (limit : digits s ≤ capacity s) :
    direct s budget = BitPrivateRankInput.rankThen s.q s.M s.V s.Q s.r s.slope (fun rank =>
      ret ((PhysicalStripRank.decode s.q s.M s.V s.Q s.r s.slope rank).map
        (fun p => (p,BitPrivatePointInput.rawTest p)))) := by
  funext bits
  let k := digits s
  let c := quotes s
  have pay : c.count+1+k*(c.digit+1)+(c.locate+1)+(c.guard+1) ≤ budget := by
    apply le_trans _ enough
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ limit) _) _) _
  have widthEq : ((ReachedStripDigit.population s.q s.M s.V s.Q s.r s.slope)-1).size = k := by
    simp only [k,digits,ReachedStripDigit.population,BitPrivateStripFloorPrice.prefix_value]
  change BitPrivateBudgetedRank.output s c (1+(capacity s+2)) budget bits = _
  rw [BitPrivateRankInput.rankThen,BitPrivateRankInput.rankInput,widthEq]
  cases read : readWord k bits with
  | none =>
    have countFits : c.count+1 ≤ budget := by
      unfold allowance at enough
      exact (Nat.le_add_right _ _ |>.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans enough
    have result := short_rank s c k 0 bits read (capacity s+2) (budget-(c.count+1))
    have first : BitLazyPrivateClock.run (step s c) ((capacity s+2)+1) budget .count bits =
        let paid := BitLazyPrivateClock.run (step s c) (capacity s+2) (budget-(c.count+1)) (.rank k 0) bits
        ⟨c.count+1+paid.paid,paid.draws,paid.result⟩ := by
      rw [BitLazyPrivateClock.run]
      simp only [step, if_pos countFits, k, digits]
    rw [BitPrivateBudgetedRank.output, Nat.add_comm 1, first]
    simp only [result, transform,thenRead,digitInput,read,Option.map_none]
  | some hit =>
    rcases hit with ⟨w,tail⟩
    have fuelEq : capacity s = k+(capacity s-k) := by omega
    have paid := BitPrivateBudgetedRank.rank_resolved s c k w bits tail read rfl (capacity s-k) budget pay
    rw [show 1+(capacity s+2) = 1+(k+((capacity s-k)+2)) by omega, paid]
    simp only [transform,thenRead,digitInput,read,ret]

end BitPrivateBoundedFront

set_option linter.hashCommand false in
#print axioms BitPrivateBoundedFront.direct_eq
