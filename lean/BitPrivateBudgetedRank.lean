module

public import BitLazyPrivateClock
public import BitPrivateStripDecodePrice
public import BitPrivateRawWidth

@[expose] public section

/-! A private raw proposal can be interrupted before the four floor sums,
before each coin and before the primality and gcd check. -/
namespace BitPrivateBudgetedRank

open BitLazyPrivateClock (Pending run)
open KalaiExactCoin (Word value readWord)
open SmallFactorStreamedTrials (Input transform)
set_option maxHeartbeats 2100000
set_option maxRecDepth 11000

abbrev Point := ℕ × ℕ
abbrev Result := Option (Point × Bool)

structure Strip where
  q : ℕ
  M : ℕ
  V : ℕ
  Q : ℕ
  r : ℕ
  slope : ℕ

structure Charges where
  count : ℕ
  digit : ℕ
  locate : ℕ
  guard : ℕ

def width (s : Strip) : ℕ :=
  max s.q.size (max s.M.size (max s.V.size (max s.Q.size (max s.r.size s.slope.size))))

def floorUnitPrice (s : Strip) : ℕ := 64*(16*(width s+1))^2

def guardPrice (s : Strip) : ℕ :=
  128*(NativeLiteralPrimeTest.constant+1)*(8+NativeLiteralPrimeTest.constant.size)^2*(s.V.size+1)^8 +
    64*(s.V.size+1)^3

/-- These quotations use only cached widths, the two coordinate bounds
and one multiplication of the supplied moduli. -/
def quotes (s : Strip) : Charges :=
  let w := width s
  let unit := floorUnitPrice s
  ⟨unit*(8*(s.Q*s.q).size+11),16*(w+1)^2,
    unit*BitPrivateStripDecodePrice.debitLimit s.q s.V s.Q,guardPrice s⟩

inductive State where
  | count
  | rank (left : ℕ) (acc : ℕ)
  | point (v : Point)
  | completed (value : Result)

def step (s : Strip) (c : Charges) : State → Pending State Result
  | .count => .work c.count fun _ =>
    let count := BitPrivateStripFloorPrice.prefixMeter s.q s.M s.V s.Q s.r s.slope (PhysicalStripPrefix.length s.V)
    .rank (count.1-1).size 0
  | .rank 0 rank => .work c.locate fun _ =>
    let out := BitPrivateStripDecodePrice.decode s.q s.M s.V s.Q s.r s.slope rank
    match out.1 with
    | none => .completed none
    | some v => .point v
  | .rank (left+1) acc => .fair c.digit fun take =>
    .rank left (2*acc + (if take then 1 else 0))
  | .point v => .work c.guard fun _ =>
    let checked := BitPrivateRawPrice.decideRaw v
    .completed (some (v,checked.1))
  | .completed out => .halt (some out)

private theorem at_count (s : Strip) (c : Charges) : step s c .count = .work c.count (fun _ =>
    .rank ((BitPrivateStripFloorPrice.prefixMeter s.q s.M s.V s.Q s.r s.slope
      (PhysicalStripPrefix.length s.V)).1-1).size 0) := rfl

private theorem at_digit (s : Strip) (c : Charges) (k acc : ℕ) :
    step s c (.rank (k+1) acc) = .fair c.digit (fun take =>
      .rank k (2*acc + (if take then 1 else 0))) := rfl

private theorem at_location (s : Strip) (c : Charges) (rank : ℕ) :
    step s c (.rank 0 rank) = .work c.locate (fun _ =>
      match (BitPrivateStripDecodePrice.decode s.q s.M s.V s.Q s.r s.slope rank).1 with
      | none => .completed none
      | some v => .point v) := rfl

private theorem at_point (s : Strip) (c : Charges) (v : Point) :
    step s c (.point v) = .work c.guard (fun _ => .completed (some (v,(BitPrivateRawPrice.decideRaw v).1))) := rfl

private theorem at_done (s : Strip) (c : Charges) (z : Result) :
    step s c (.completed z) = .halt (some z) := rfl

private theorem run_done (s : Strip) (c : Charges) (z : Result) (fuel budget : ℕ) (bits : List Bool) :
    run (step s c) fuel budget (.completed z) bits = ⟨0,0,some z⟩ := by
  cases fuel <;> rfl

def output (s : Strip) (c : Charges) (fuel budget : ℕ) : Input Result := fun bits =>
  let receipt := run (step s c) fuel budget .count bits
  receipt.result.map (fun a => (a,bits.drop receipt.draws))

theorem count_blocked (s : Strip) (c : Charges) (fuel budget : ℕ) (bits : List Bool)
    (miss : budget < c.count+1) : output s c (fuel+1) budget bits = none := by
  unfold output
  rw [BitLazyPrivateClock.blocked_work _ _ _ _ _ _ _ rfl miss]
  rfl

theorem sufficient_count (s : Strip) :
    floorUnitPrice s * (BitPrivateStripFloorPrice.prefixMeter s.q s.M s.V s.Q s.r s.slope
      (PhysicalStripPrefix.length s.V)).2 ≤ (quotes s).count :=
  Nat.mul_le_mul_left _ (BitPrivateStripFloorPrice.prefix_bound _ _ _ _ _ _ _)

theorem sufficient_location (s : Strip) (rank : ℕ) :
    floorUnitPrice s * (BitPrivateStripDecodePrice.decode s.q s.M s.V s.Q s.r s.slope rank).2 ≤ (quotes s).locate :=
  Nat.mul_le_mul_left _ (BitPrivateStripDecodePrice.decode_bound _ _ _ _ _ _ _)

theorem sufficient_guard (s : Strip) (v : Point) (v1 : v.1 ≤ s.V) (v2 : v.2 ≤ s.V) :
    (BitPrivateRawPrice.decideRaw v).2 ≤ (quotes s).guard := BitPrivateRawWidth.raw_clock v v1 v2

private theorem drop_word {k : ℕ} {w : Word k} {bits tail : List Bool}
    (read : readWord k bits = some (w,tail)) : bits.drop k = tail := by
  induction k generalizing bits tail with
  | zero =>
    simp only [readWord, Option.some.injEq] at read
    exact congrArg Prod.snd read
  | succ k ih =>
    cases bits with
    | nil => simp [readWord] at read
    | cons b bits =>
      cases saved : readWord k bits with
      | none => simp [readWord,saved] at read
      | some piece =>
        rcases piece with ⟨w',rest⟩
        simp only [readWord,saved] at read
        have same : ((b,w'),rest) = (w,tail) := Option.some.inj read
        exact (ih saved).trans (congrArg Prod.snd same)

private theorem read_rank (s : Strip) (c : Charges) (k acc : ℕ) (w : Word k)
    (bits tail : List Bool) (read : readWord k bits = some (w,tail)) (fuel budget : ℕ)
    (enough : k*(c.digit+1) ≤ budget) :
    run (step s c) (k+fuel) budget (.rank k acc) bits =
      let z := run (step s c) fuel (budget-k*(c.digit+1)) (.rank 0 (acc*2^k+value k w)) tail
      ⟨k*(c.digit+1)+z.paid,k+z.draws,z.result⟩ := by
  induction k generalizing bits tail acc budget with
  | zero =>
    simp only [readWord, Option.some.injEq] at read
    rw [←show bits = tail from congrArg Prod.snd read]
    simp only [Nat.zero_add, Nat.zero_mul, Nat.sub_zero, pow_zero, Nat.mul_one, value, Nat.add_zero]
  | succ k ih =>
    cases bits with
    | nil => simp [readWord] at read
    | cons b bits =>
      cases earlier : readWord k bits with
      | none => simp [readWord,earlier] at read
      | some piece =>
        rcases piece with ⟨low,rest⟩
        simp only [readWord,earlier,Option.map_some,Option.some.injEq,Prod.mk.injEq] at read
        rcases read with ⟨rfl,rfl⟩
        rw [Nat.succ_mul] at enough
        have one : c.digit+1 ≤ budget := (Nat.le_add_left _ _).trans enough
        have more : k*(c.digit+1) ≤ budget-(c.digit+1) := by omega
        have accumulated : (2*acc+(if b then 1 else 0))*2^k+value k low =
            acc*2^(k+1)+value (k+1) (b,low) := by
          cases b <;> simp only [if_true,if_false,Bool.false_eq_true, value, pow_succ] <;> ring
        rw [Nat.succ_add, BitLazyPrivateClock.run, at_digit]
        dsimp only
        rw [if_pos one]
        rw [ih _ _ _ _ earlier _ more, accumulated]
        have remaining : budget-(c.digit+1)-k*(c.digit+1) = budget-(k+1)*(c.digit+1) := by
          rw [Nat.succ_mul]; omega
        rw [remaining]
        simp only [Nat.succ_mul]
        congr 1 <;> omega

theorem rank_resolved (s : Strip) (c : Charges) (k : ℕ) (w : Word k)
    (bits tail : List Bool) (read : readWord k bits = some (w,tail))
    (kEq : k = ((BitPrivateStripFloorPrice.prefixMeter s.q s.M s.V s.Q s.r s.slope
      (PhysicalStripPrefix.length s.V)).1-1).size)
    (fuel budget : ℕ) (enough : c.count+1+k*(c.digit+1)+(c.locate+1)+(c.guard+1) ≤ budget) :
    output s c (1+(k+(fuel+2))) budget bits = some
      ((PhysicalStripRank.decode s.q s.M s.V s.Q s.r s.slope (value k w)).map
        (fun p => (p,BitPrivatePointInput.rawTest p)), tail) := by
  have countFits : c.count+1 ≤ budget :=
    ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))).trans enough
  have readsFit : k*(c.digit+1) ≤ budget-(c.count+1) := by omega
  have locFits : c.locate+1 ≤ budget-(c.count+1)-k*(c.digit+1) := by omega
  have guardFits : c.guard+1 ≤ budget-(c.count+1)-k*(c.digit+1)-(c.locate+1) := by omega
  unfold output
  rw [Nat.add_comm 1, BitLazyPrivateClock.run, at_count]
  dsimp only
  rw [if_pos countFits]
  dsimp only
  rw [←kEq, read_rank s c k 0 w bits tail read (fuel+2) _ readsFit]
  simp only [Nat.zero_mul,Nat.zero_add, BitLazyPrivateClock.run, at_location, if_pos locFits]
  cases found : (BitPrivateStripDecodePrice.decode s.q s.M s.V s.Q s.r s.slope (value k w)).1 with
  | none =>
    simp only [found, BitLazyPrivateClock.run, run_done, at_done, Option.map, Nat.add_zero,
      ←BitPrivateStripDecodePrice.decode_value, drop_word read]
  | some p =>
    simp only [found, BitLazyPrivateClock.run, at_point, run_done, at_done, Option.map, Nat.add_zero, if_pos guardFits,
      BitPrivateRawPrice.raw_value, ←BitPrivateStripDecodePrice.decode_value, drop_word read]

end BitPrivateBudgetedRank

set_option linter.hashCommand false in
#print axioms BitPrivateBudgetedRank.rank_resolved
