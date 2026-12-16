module

public import Mathlib.Data.Nat.Prime.Factorial
public import BitGenusAnalyticAnchorData

@[expose] public section

/-! Astra 6.2. A structurally recursive divisor test for closed computations. -/
namespace BitGenusAnalyticAnchorData
open scoped BigOperators

def noSmallDivisor (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | steps+1, d =>
      if d*d > n then true
      else if n % d = 0 then false
      else noSmallDivisor n steps (d+1)

theorem noSmallDivisor_iff (n k d : ℕ) :
    noSmallDivisor n k d = true ↔ ∀ q, d ≤ q → q < d+k → q*q ≤ n → ¬q ∣ n := by
  induction k generalizing d with
  | zero =>
    simp only [noSmallDivisor, true_iff, Nat.add_zero]
    intro q hq hqd
    omega
  | succ k ih =>
    simp only [noSmallDivisor]
    split
    · rename_i hd
      simp only [true_iff]
      intro q hq _ hs
      exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul hq hq).trans hs)) hd)
    · rename_i hd
      split
      · rename_i hmod
        simp only [Bool.false_eq_true, false_iff]
        intro all
        exact all d (by omega) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
      · rename_i hmod
        rw [ih]
        constructor
        · intro all q hq hqk hs
          rcases eq_or_lt_of_le hq with same | later
          · subst q
            exact fun div => hmod (Nat.mod_eq_zero_of_dvd div)
          · exact all q (by omega) (by omega) hs
        · intro all q hq hqk hs
          exact all q (by omega) (by omega) hs

def trialPrime (n : ℕ) : Bool := decide (2 ≤ n) && noSmallDivisor n 315 2

theorem trialPrime_iff {n : ℕ} (hn : n ≤ 100000) :
    trialPrime n = true ↔ n.Prime := by
  rw [trialPrime, Bool.and_eq_true, noSmallDivisor_iff, Nat.prime_def_le_sqrt]
  simp only [decide_eq_true_eq, Nat.le_sqrt]
  constructor
  · rintro ⟨hn2, all⟩
    refine ⟨hn2, fun q hq hs => all q hq ?_ hs⟩
    by_contra notLt
    have hq' : 317 ≤ q := by omega
    have lower := Nat.mul_le_mul hq' hq'
    omega
  · exact fun ⟨hn2, all⟩ => ⟨hn2, fun q hq _ hs => all q hq hs⟩

/-- A fixed modulus containing every possible least prime divisor
of a composite at most 100000. -/
def sieveModulus : ℕ := 2056410584625275766114028688447474898050031704140968880610463735137473228595357640756197482760266023554168997586263919592886961249203349409557483536185374089092162349203260295131995580244836442680530520584901224764154954784360196586343451176126732634017946352199073308615878945685598982935022304287390316815402451985028639469728043315654079013700475646408464715509484032392283497998462422163717482998384498259564343998428185026720745307477933434532173854771549240804120160837896163757248489877840750268102837798901571619347642477742032446259650901942078749554461423850941631692800000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 12000 in
private theorem sieveModulus_eq : sieveModulus = (316:ℕ).factorial := by decide

def fastPrime (n : ℕ) : Bool :=
  if n ≤ 316 then trialPrime n else decide (Nat.gcd n sieveModulus = 1)

theorem fastPrime_iff {n : ℕ} (hn : n ≤ 100000) :
    fastPrime n = true ↔ n.Prime := by
  by_cases small : n ≤ 316
  · rw [fastPrime, if_pos small]
    exact trialPrime_iff hn
  rw [fastPrime, if_neg small, decide_eq_true_eq, sieveModulus_eq]
  constructor
  · intro hg
    by_contra np
    let d := n.minFac
    have dp : d.Prime := Nat.minFac_prime (by omega)
    have dsq : d*d ≤ n := by
      simpa only [d, pow_two] using Nat.minFac_sq_le_self (by omega) np
    have low : d ≤ 316 := by
      by_contra high
      have h : 317 ≤ d := by omega
      have := Nat.mul_le_mul h h
      omega
    have both := Nat.dvd_gcd (Nat.minFac_dvd n) (dp.dvd_factorial.mpr low)
    rw [hg] at both
    exact dp.ne_one (Nat.dvd_one.mp both)
  · intro prime
    exact prime.coprime_iff_not_dvd.mpr (fun hd => small (prime.dvd_factorial.mp hd))

def sumLength (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumLength f a k + if fastPrime (a+k+1) then f (a+k+1) else 0

private theorem sumLength_eq (f : ℕ → ℕ) (a k : ℕ) (hb : a+k ≤ 100000) :
    sumLength f a k = ∑ p ∈ block a (a+k), f p := by
  induction k with
  | zero => simp [sumLength, block]
  | succ k ih =>
    have hi : a+k ≤ 100000 := by omega
    have next : a+k+1 ≤ 100000 := by omega
    rw [show a+(k+1)=a+k+1 by omega, sumLength, ih hi,
      block_split (by omega : a ≤ a+k) (Nat.le_succ (a+k)),
      Finset.sum_union (block_disjoint a (a+k) (a+k+1))]
    have one : block (a+k) (a+k+1) = ({a+k+1} : Finset ℕ).filter Nat.Prime := by
      rw [block, Nat.Ioc_succ_singleton]
    rw [one, Finset.sum_filter, Finset.sum_singleton]
    by_cases h : fastPrime (a+k+1) = true
    · rw [if_pos h, if_pos ((fastPrime_iff next).mp h)]
    · rw [if_neg h, if_neg (fun hp => h ((fastPrime_iff next).mpr hp))]

def fastWeightSum (a b : ℕ) : ℕ := sumLength weight a (b-a)

def fastLog2 (n : ℕ) : ℕ :=
  if n < 2 then 0 else
  if n < 4 then 1 else
  if n < 8 then 2 else
  if n < 16 then 3 else
  if n < 32 then 4 else
  if n < 64 then 5 else
  if n < 128 then 6 else
  if n < 256 then 7 else
  if n < 512 then 8 else
  if n < 1024 then 9 else
  if n < 2048 then 10 else
  if n < 4096 then 11 else
  if n < 8192 then 12 else
  if n < 16384 then 13 else
  if n < 32768 then 14 else
  if n < 65536 then 15 else
  16

private theorem fastLog2_eq {n : ℕ} (nz : n ≠ 0) (hn : n ≤ 100000) :
    fastLog2 n = Nat.log2 n := by
  have of_bounds (k : ℕ) (lo : 2^k ≤ n) (hi : n < 2^(k+1)) : k = n.log2 :=
    Nat.le_antisymm ((Nat.le_log2 nz).mpr lo) (Nat.lt_succ_iff.mp ((Nat.log2_lt nz).mpr hi))
  unfold fastLog2
  by_cases h0 : n < 2
  · rw [if_pos h0]
    exact of_bounds 0 (by omega) h0
  rw [if_neg h0]
  by_cases h1 : n < 4
  · rw [if_pos h1]
    exact of_bounds 1 (le_of_not_gt h0) h1
  rw [if_neg h1]
  by_cases h2 : n < 8
  · rw [if_pos h2]
    exact of_bounds 2 (le_of_not_gt h1) h2
  rw [if_neg h2]
  by_cases h3 : n < 16
  · rw [if_pos h3]
    exact of_bounds 3 (le_of_not_gt h2) h3
  rw [if_neg h3]
  by_cases h4 : n < 32
  · rw [if_pos h4]
    exact of_bounds 4 (le_of_not_gt h3) h4
  rw [if_neg h4]
  by_cases h5 : n < 64
  · rw [if_pos h5]
    exact of_bounds 5 (le_of_not_gt h4) h5
  rw [if_neg h5]
  by_cases h6 : n < 128
  · rw [if_pos h6]
    exact of_bounds 6 (le_of_not_gt h5) h6
  rw [if_neg h6]
  by_cases h7 : n < 256
  · rw [if_pos h7]
    exact of_bounds 7 (le_of_not_gt h6) h7
  rw [if_neg h7]
  by_cases h8 : n < 512
  · rw [if_pos h8]
    exact of_bounds 8 (le_of_not_gt h7) h8
  rw [if_neg h8]
  by_cases h9 : n < 1024
  · rw [if_pos h9]
    exact of_bounds 9 (le_of_not_gt h8) h9
  rw [if_neg h9]
  by_cases h10 : n < 2048
  · rw [if_pos h10]
    exact of_bounds 10 (le_of_not_gt h9) h10
  rw [if_neg h10]
  by_cases h11 : n < 4096
  · rw [if_pos h11]
    exact of_bounds 11 (le_of_not_gt h10) h11
  rw [if_neg h11]
  by_cases h12 : n < 8192
  · rw [if_pos h12]
    exact of_bounds 12 (le_of_not_gt h11) h12
  rw [if_neg h12]
  by_cases h13 : n < 16384
  · rw [if_pos h13]
    exact of_bounds 13 (le_of_not_gt h12) h13
  rw [if_neg h13]
  by_cases h14 : n < 32768
  · rw [if_pos h14]
    exact of_bounds 14 (le_of_not_gt h13) h14
  rw [if_neg h14]
  by_cases h15 : n < 65536
  · rw [if_pos h15]
    exact of_bounds 15 (le_of_not_gt h14) h15
  rw [if_neg h15]
  exact of_bounds 16 (le_of_not_gt h15) (by change n < 131072; omega)


def fastBitSum (a b : ℕ) : ℕ := sumLength fastLog2 a (b-a)

theorem fastWeight_eq {a b : ℕ} (hb : b ≤ 100000) : fastWeightSum a b = weightSum a b := by
  by_cases ab : a ≤ b
  · unfold fastWeightSum weightSum
    have shape : a+(b-a)=b := by omega
    simpa only [shape] using sumLength_eq weight a (b-a) (by omega)
  · have zero : b-a=0 := by omega
    have empty : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [fastWeightSum, weightSum, block, zero, sumLength, empty]

theorem fastBit_eq {a b : ℕ} (hb : b ≤ 100000) : fastBitSum a b = bitSum a b := by
  by_cases ab : a ≤ b
  · unfold fastBitSum bitSum
    have shape : a+(b-a)=b := by omega
    calc
      _ = ∑ p ∈ block a b, fastLog2 p := by
        simpa only [shape] using sumLength_eq fastLog2 a (b-a) (by omega)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have h := Finset.mem_filter.mp hp
        exact fastLog2_eq h.2.ne_zero ((Finset.mem_Ioc.mp h.1).2.trans hb)
  · have zero : b-a=0 := by omega
    have empty : Finset.Ioc a b = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [fastBitSum, bitSum, block, zero, sumLength, empty]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem fastPilot : fastWeightSum 99500 100000 = 4545 := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem fastBitPilot : fastBitSum 12500 13000 = 715 := by decide

end BitGenusAnalyticAnchorData
