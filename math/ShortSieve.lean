module

public import SmoothPatternCounts

@[expose] public section

/-! Astra 6.2. A truncated sieve with individual relative errors on the
small-prime intersections and only first moments for the large primes. -/
namespace ShortSieve
open Finset SieveTruncation SieveObservations
open scoped BigOperators Classical
variable {ι Ω : Type*} [DecidableEq ι]

theorem degreeBudgets (s : Finset ι) (k : ℕ) (a : Finset ι → ℝ) (nn : ∀v⊆s,0≤a v) :
    (∑ j∈range (k+1), ∑ v∈s.powersetCard j,a v) ≤ ∑ v∈s.powerset,a v := by
  classical
  simp_rw [powersetCard_eq_filter,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro v hv
  by_cases yes : v.card∈range (k+1)
  · simp [yes]
  · simp [yes,nn v (mem_powerset.mp hv)]

theorem elemOne (s : Finset ι) (a : ι → ℝ) : elem s a 1=∑ p∈s,a p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [elemEmpty]
  | @insert p s pn ih => rw [show 1=0+1 by decide,elemInsert s a pn 0,elemZero,sum_insert pn,← ih];ring

theorem «omit» (E : Finset ι) (S : Finset ι) (a : ι → ℝ) (sub : S⊆E)
    (unit : ∀p∈E,0≤a p ∧ a p≤1) :
    |(∏ p∈S,(1-a p))-(∏ p∈E,(1-a p))|≤∑ p∈E\S,a p := by
  classical
  let T := E\S
  have hb := truncation T a (fun p hp => unit p (mem_sdiff.mp hp).1) 1
  simp only [partialSum,sum_range_one,pow_zero,one_mul,elemZero,elemOne] at hb
  have su : 0≤∏ p∈S,(1-a p) := prod_nonneg fun p hp => sub_nonneg.mpr (unit p (sub hp)).2
  have so : (∏ p∈S,(1-a p))≤1 := (prod_le_prod₀ (fun p hp => sub_nonneg.mpr (unit p (sub hp)).2)
    (fun p hp => sub_le_self 1 (unit p (sub hp)).1)).trans_eq (by simp)
  rw [← prod_sdiff sub,show (∏ p∈S,(1-a p))-(∏ p∈E\S,(1-a p))* (∏ p∈S,(1-a p)) =
    (∏ p∈S,(1-a p))*(1-∏ p∈T,(1-a p)) by ring,abs_mul,abs_of_nonneg su,abs_sub_comm 1]
  exact (mul_le_of_le_one_left (abs_nonneg _) so).trans hb

/-- Only the small primes occur in products of order up to k. Every
large prime occurs separately in the hypotheses even when k grows. -/
theorem split (E S : Finset ι) (sub : S⊆E) (o : Finset Ω) (a : ι → ℝ) (b : Ω → ι → ℝ)
    (M ε : ℝ) (k : ℕ) (mz : 0≤M) (ez : 0≤ε) (unit : ∀p∈E,0≤a p ∧ a p≤1)
    (obs : ∀x∈o, ∀p∈E,0≤b x p ∧ b x p≤1)
    (small : ∀v⊆S,v.card≤k →
      |(∑ x∈o,∏ p∈v,b x p)-M*(∏ p∈v,a p)|≤M*ε*(∏ p∈v,a p))
    (large : ∀p∈E\S, (∑ x∈o,b x p)≤M*(1+ε)*a p) :
    |(∑ x∈o,∏ p∈E,(1-b x p))-M*(∏ p∈E,(1-a p))|≤
      2*M*(∑ p∈S,a p)^k/(k.factorial:ℝ)+M*ε*(∏ p∈S,(1+a p))+M*(2+ε)*(∑ p∈E\S,a p) := by
  classical
  let A (s : Finset ι) := ∑ x∈o,∏ p∈s,(1-b x p)
  let P (s : Finset ι) := ∏ p∈s,(1-a p)
  let err (v : Finset ι) := M*ε*(∏ p∈v,a p)
  have cnt := individually S o a b (fun _ => (1:ℝ)) M err k mz (fun _ _ => zero_le_one)
    (fun p hp => unit p (sub hp)) (fun x hx p hp => obs x hx p (sub hp))
    (by simpa only [one_mul] using small)
  simp only [one_mul] at cnt
  have budgets := degreeBudgets S k err (fun v hv => mul_nonneg (mul_nonneg mz ez)
    (prod_nonneg fun p hp => (unit p (sub (hv hp))).1))
  have sumErr : (∑ v∈S.powerset,err v)=M*ε*(∏ p∈S,(1+a p)) := by
    rw [SmoothPatternCounts.productExpansion,mul_sum]
  rw [sumErr] at budgets
  have smallError := cnt.trans (add_le_add_right budgets _)
  have remObs : |A E-A S|≤M*(1+ε)*(∑ p∈E\S,a p) := by
    dsimp only [A];rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have per (x) (hx : x∈o) : |(∏ p∈E,(1-b x p))-(∏ p∈S,(1-b x p))|≤∑ p∈E\S,b x p := by
      rw [abs_sub_comm];exact «omit» E S (b x) sub (obs x hx)
    apply (sum_le_sum per).trans
    rw [sum_comm,mul_sum]
    exact sum_le_sum large
  have remMain : |M*P S-M*P E|≤M*(∑ p∈E\S,a p) := by
    rw [← mul_sub,abs_mul,abs_of_nonneg mz]
    exact mul_le_mul_of_nonneg_left («omit» E S a sub unit) mz
  have total := abs_sub_le (A E) (A S) (M*P E)
  have subErr := abs_sub_le (A S) (M*P S) (M*P E)
  change |A S-M*P S|≤_ at smallError
  change |A E-M*P E|≤_
  linarith only [total,subErr,smallError,remObs,remMain]

end ShortSieve
#print axioms ShortSieve.degreeBudgets
#print axioms ShortSieve.«omit»
#print axioms ShortSieve.split
