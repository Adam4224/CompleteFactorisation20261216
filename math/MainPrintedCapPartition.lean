module

public import MainReciprocalChildSum
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-! Astra 6.2. Exact accounting for a label that skips a recursive
main level, including endpoint primes and the cumulative carry term. -/
noncomputable section
namespace MainPrintedCapPartition
open Finset MainNativeBandCalibration MainReciprocalChildSum
open scoped Classical BigOperators

def bandMass (a b : ℕ) (g : ℕ→ℝ) : ℝ :=
  ∑p∈PrimeCharacteristic.primes (2^a) (2^b),g p

theorem split {a b c : ℕ} (ab : a≤b) (bc : b≤c) (g : ℕ→ℝ) :
    bandMass a b g+bandMass b c g=bandMass a c g := by
  simp only [bandMass,PrimeCharacteristic.primes,sum_filter]
  exact sum_Ioc_consecutive _ (Nat.pow_le_pow_right (by decide) ab)
    (Nat.pow_le_pow_right (by decide) bc)

theorem octaves {b c : ℕ} (bc : b≤c) (g : ℕ→ℝ) :
    (∑k∈Ico b c,∑p∈parentBand k,g p)=bandMass b c g := by
  induction c,bc using Nat.le_induction with
  | base => simp [bandMass,PrimeCharacteristic.primes]
  | succ j bj ih =>
    rw [sum_Ico_succ_top bj,ih]
    have step : (∑p∈parentBand j,g p)=bandMass j (j+1) g := by
      simp only [parentBand,CompleteBandMoment.band,bandMass,pow_succ,Nat.mul_comm]
    rw [step]
    exact split bj (Nat.le_succ _) g

/-- The bound for a newly failing parent band joins the same-tape
mass of carried smaller labels. The carry coefficient is exactly one. -/
theorem carry {a b c : ℕ} (ab : a≤b) (bc : b≤c) (g : ℕ→ℝ) (A R : ℝ)
    (parent : (∑k∈Ico b c,∑p∈parentBand k,g p)≤A*bandMass a b g+R) :
    bandMass a c g≤(1+A)*bandMass a b g+R := by
  rw [←split ab bc g]
  rw [octaves bc] at parent
  linarith only [parent]

/-- At the printed caps the child mass and the telescoping parent
partition use exactly the same endpoints and count each eligible prime once. -/
theorem printed (N e : ℕ) (θ : ℝ)
    (lo : FifthWindowCase.baseBits N≤MainInternalPhysicalEndpoint.next N e θ)
    (hi : MainInternalPhysicalEndpoint.next N e θ≤e) (g : ℕ→ℝ) :
    bandMass (FifthWindowCase.baseBits N) e g=
      (∑q : ChildPrime N e θ,g q.val)+
      ∑k∈valid N e θ,∑p∈parentBand k,g p := by
  rw [←split lo hi g,←octaves hi g]
  congr 1
  change (∑p∈childPrimes N e θ,g p)=∑q : ChildPrime N e θ,g q.val
  rw [show (univ : Finset (ChildPrime N e θ))=(childPrimes N e θ).attach from univ_eq_attach _]
  exact (sum_attach (childPrimes N e θ) g).symm
/-- Harmonic loss for all new parents after the complete octave
partition, with the actual endpoint (including the top endpoint). -/
theorem reciprocal {b c : ℕ} (bc : b≤c) :
    (∑k∈Ico b c,∑p∈parentBand k,(1:ℝ)/p)≤1+Real.log ((2^c:ℕ):ℝ) := by
  rw [octaves bc]
  have sub : PrimeCharacteristic.primes (2^b) (2^c)⊆Icc 1 (2^c) := by
    intro p hp
    obtain ⟨rr,pr⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨pr.pos,(mem_Ioc.mp rr).2⟩
  have h := harmonic_le_one_add_log (2^c)
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _=>div_nonneg zero_le_one (Nat.cast_nonneg p))).trans
    (by simpa only [one_div] using h)

end MainPrintedCapPartition
#print axioms MainPrintedCapPartition.printed
#print axioms MainPrintedCapPartition.carry

#print axioms MainPrintedCapPartition.reciprocal
