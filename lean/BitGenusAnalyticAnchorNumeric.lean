module

public import Batteries.Tactic.OpenPrivate
public import BitGenusAnalyticAnchorCore
import all BitGenusAnalyticAnchorCore
import all LPPPrimeProductSmall

@[expose] public section

/-! Astra 6.2. Rational enclosures at the computed interval endpoints for the finite prime product. -/
noncomputable section
namespace BitGenusAnalyticAnchor
open LPPPrimeProduct59 BitGenusAnalyticAnchorData
open private expUpper from LPPPrimeProductSmall
open private lower_scale upper_inverse from BitGenusAnalyticAnchorCore

set_option maxHeartbeats 32000000
set_option maxRecDepth 30000

structure EndpointSums : Prop where
  bits79 : bitSum 0 79 = 91
  weights160 : weightSum 79 160 = 1314637
  bits160 : bitSum 0 160 = 187
  weights400 : weightSum 79 400 = 2914077
  bits400 : bitSum 0 400 = 498
  weights1400 : weightSum 79 1400 = 4768676
  bits1400 : bitSum 0 1400 = 1825
  weights6000 : weightSum 79 6000 = 6589934
  bits6000 : bitSum 0 6000 = 8128
  weights25000 : weightSum 79 25000 = 8104001
  bits25000 : bitSum 0 25000 = 34472
  weights100000 : weightSum 79 100000 = 9387402

variable (E : EndpointSums)
include E

private theorem lower79 : ((413/100:ℚ):ℝ) ≤ scale (primes 79) := by
  have hl := lower_scale (x := 79) (l := 413/100) (by norm_num) (by norm_num) (by
    rw [E.bits79]
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hl

private theorem upper160 : (fraction (primes 160))⁻¹ ≤ ((917/100:ℚ):ℝ) := by
  have hu := upper_inverse (u := 917/100) (by decide) E.weights160 (by norm_num) (by
    norm_num [base, expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hu

private theorem lower160 : ((485/100:ℚ):ℝ) ≤ scale (primes 160) := by
  have hl := lower_scale (x := 160) (l := 485/100) (by norm_num) (by norm_num) (by
    rw [E.bits160]
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hl

private theorem upper400 : (fraction (primes 400))⁻¹ ≤ ((1076/100:ℚ):ℝ) := by
  have hu := upper_inverse (u := 1076/100) (by decide) E.weights400 (by norm_num) (by
    norm_num [base, expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hu

private theorem lower400 : ((583/100:ℚ):ℝ) ≤ scale (primes 400) := by
  have hl := lower_scale (x := 400) (l := 583/100) (by norm_num) (by norm_num) (by
    rw [E.bits400]
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hl

private theorem upper1400 : (fraction (primes 1400))⁻¹ ≤ ((1295/100:ℚ):ℝ) := by
  have hu := upper_inverse (u := 1295/100) (by decide) E.weights1400 (by norm_num) (by
    norm_num [base, expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hu

private theorem lower1400 : ((713/100:ℚ):ℝ) ≤ scale (primes 1400) := by
  have hl := lower_scale (x := 1400) (l := 713/100) (by norm_num) (by norm_num) (by
    rw [E.bits1400]
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hl

private theorem upper6000 : (fraction (primes 6000))⁻¹ ≤ ((1554/100:ℚ):ℝ) := by
  have hu := upper_inverse (u := 1554/100) (by decide) E.weights6000 (by norm_num) (by
    norm_num [base, expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hu

private theorem lower6000 : ((862/100:ℚ):ℝ) ≤ scale (primes 6000) := by
  have hl := lower_scale (x := 6000) (l := 862/100) (by norm_num) (by norm_num) (by
    rw [E.bits6000]
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hl

private theorem upper25000 : (fraction (primes 25000))⁻¹ ≤ ((1808/100:ℚ):ℝ) := by
  have hu := upper_inverse (u := 1808/100) (by decide) E.weights25000 (by norm_num) (by
    norm_num [base, expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hu

private theorem lower25000 : ((1007/100:ℚ):ℝ) ≤ scale (primes 25000) := by
  have hl := lower_scale (x := 25000) (l := 1007/100) (by norm_num) (by norm_num) (by
    rw [E.bits25000]
    norm_num [expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hl

theorem upper100000 : (fraction (primes 100000))⁻¹ ≤ ((2060/100:ℚ):ℝ) := by
  have hu := upper_inverse (u := 2060/100) (by decide) E.weights100000 (by norm_num) (by
    norm_num [base, expUpper, Finset.sum_range_succ, Nat.factorial])
  exact hu

theorem finite_of_endpoints (x : ℕ) (hx : x < 100000) : (1/5:ℝ) ≤ (value (primes x))^2 := by
  by_cases hs : x < 79
  · exact LPPPrimeProductSmall.small x hs
  by_cases h160 : x ≤ 160
  · exact interval (a := 79) (b := 160) (l := 413/100) (u := 917/100) (by omega) h160
      (lower79 E) (upper160 E) (by norm_num) (by norm_num) (by norm_num)
  by_cases h400 : x ≤ 400
  · exact interval (a := 160) (b := 400) (l := 485/100) (u := 1076/100) (by omega) h400
      (lower160 E) (upper400 E) (by norm_num) (by norm_num) (by norm_num)
  by_cases h1400 : x ≤ 1400
  · exact interval (a := 400) (b := 1400) (l := 583/100) (u := 1295/100) (by omega) h1400
      (lower400 E) (upper1400 E) (by norm_num) (by norm_num) (by norm_num)
  by_cases h6000 : x ≤ 6000
  · exact interval (a := 1400) (b := 6000) (l := 713/100) (u := 1554/100) (by omega) h6000
      (lower1400 E) (upper6000 E) (by norm_num) (by norm_num) (by norm_num)
  by_cases h25000 : x ≤ 25000
  · exact interval (a := 6000) (b := 25000) (l := 862/100) (u := 1808/100) (by omega) h25000
      (lower6000 E) (upper25000 E) (by norm_num) (by norm_num) (by norm_num)
  by_cases h100000 : x ≤ 100000
  · exact interval (a := 25000) (b := 100000) (l := 1007/100) (u := 2060/100) (by omega) h100000
      (lower25000 E) (upper100000 E) (by norm_num) (by norm_num) (by norm_num)
  omega

theorem anchor_of_endpoints : (fraction (primes 100000))⁻¹ ≤ (103/5:ℝ) := by
  calc
    _ ≤ ((2060/100:ℚ):ℝ) := upper100000 E
    _ = (103/5:ℝ) := by norm_num

end BitGenusAnalyticAnchor

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticAnchor.finite_of_endpoints

set_option linter.hashCommand false in
#print axioms BitGenusAnalyticAnchor.anchor_of_endpoints
