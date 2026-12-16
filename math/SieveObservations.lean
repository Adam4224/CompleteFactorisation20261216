module

public import SieveTruncation
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Astra 6.2. A finite sieve on an arbitrary physical family. Each
intersection has its own actual mass. The bound uses a uniform absolute
counting error only through order k. -/
namespace SieveObservations
open Finset SieveTruncation
open scoped BigOperators
variable {ι Ω : Type*} [DecidableEq ι]

theorem individually (s : Finset ι) (o : Finset Ω) (a : ι → ℝ) (b : Ω → ι → ℝ) (w : Ω → ℝ)
    (M : ℝ) (err : Finset ι → ℝ) (k : ℕ) (mz : 0≤M) (wz : ∀ x∈o,0≤w x)
    (unit : ∀ p∈s, 0≤a p ∧ a p≤1)
    (obs : ∀ x∈o, ∀ p∈s,0≤b x p ∧ b x p≤1)
    (joint : ∀ v⊆s, v.card≤k →
      |(∑ x∈o,w x*(∏ p∈v,b x p))-M*(∏ p∈v,a p)|≤err v) :
    |(∑ x∈o,w x*(∏ p∈s,(1-b x p)))-M*(∏ p∈s,(1-a p))| ≤
      2*M*(∑ p∈s,a p)^k/(k.factorial:ℝ) +
      (∑ j∈range (k+1), ∑ v∈s.powersetCard j,err v) := by
  classical
  let S (g : Ω → ℝ) := ∑ x∈o,w x*g x
  let P (f : ι → ℝ) := ∏ p∈s, (1-f p)
  have diff (g h : Ω → ℝ) : S g - S h = ∑ x∈o,w x*(g x-h x) := by
    simp [S,mul_sub,sum_sub_distrib]
  have elemObs (j) (hj : j≤k) :
      |S (fun x => elem s (b x) j)-M*elem s a j|≤(∑ v∈s.powersetCard j,err v) := by
    dsimp only [S,elem]
    simp_rw [mul_sum]
    rw [sum_comm,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum (fun v (hv : v∈s.powersetCard j) => joint v
      (mem_powersetCard.mp hv).1 ((mem_powersetCard.mp hv).2 ▸ hj))
  have partObs : |S (fun x => partialSum s (b x) k)-M*partialSum s a k| ≤
      (∑ j∈range k, ∑ v∈s.powersetCard j,err v) := by
    dsimp only [S,partialSum]
    simp_rw [mul_sum]
    rw [sum_comm,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    have factor : ((∑ x∈o, w x*((-1:ℝ)^j*elem s (b x) j)) - M*((-1:ℝ)^j*elem s a j)) =
        (-1:ℝ)^j*(S (fun x => elem s (b x) j)-M*elem s a j) := by
      dsimp only [S]
      rw [mul_sub,mul_sum]
      congr 1
      · exact sum_congr rfl (fun _ _ => by ring)
      · ring
    rw [factor,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact elemObs j (mem_range.mp hj).le
  have tailObs : |S (fun x => P (b x))-S (fun x => partialSum s (b x) k)| ≤
      M*elem s a k + (∑ v∈s.powersetCard k,err v) := by
    rw [diff]
    apply (abs_sum_le_sum_abs _ _).trans
    have per (x) (hx : x∈o) : |w x*(P (b x)-partialSum s (b x) k)| ≤ w x*elem s (b x) k := by
      rw [abs_mul,abs_of_nonneg (wz x hx)]
      exact mul_le_mul_of_nonneg_left (truncation s (b x) (obs x hx) k) (wz x hx)
    apply (sum_le_sum per).trans
    have ub := (abs_le.mp (elemObs k le_rfl)).2
    change S (fun x => elem s (b x) k)≤_; linarith
  have tailRef : |M*partialSum s a k-M*P a|≤M*elem s a k := by
    rw [← mul_sub,abs_mul,abs_of_nonneg mz,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (truncation s a unit k) mz
  have all := abs_sub_le (S (fun x => P (b x))) (S (fun x => partialSum s (b x) k)) (M*P a)
  have mid := abs_sub_le (S (fun x => partialSum s (b x) k)) (M*partialSum s a k) (M*P a)
  have fact : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have eb : elem s a k ≤ (∑ p∈s,a p)^k/(k.factorial:ℝ) := (le_div_iff₀ fact).mpr (by simpa [mul_comm] using factorialBound s a (fun p hp => (unit p hp).1) k)
  have ef := mul_le_mul_of_nonneg_left eb (show 0≤2*M by positivity)
  change |S (fun x => P (b x))-M*P a|≤_
  rw [sum_range_succ,mul_div_assoc]
  nlinarith only [all,mid,tailObs,partObs,tailRef,ef]

theorem comparison (s : Finset ι) (o : Finset Ω) (a : ι → ℝ) (b : Ω → ι → ℝ) (w : Ω → ℝ)
    (M e : ℝ) (k : ℕ) (mz : 0≤M) (wz : ∀ x∈o,0≤w x)
    (unit : ∀ p∈s, 0≤a p ∧ a p≤1)
    (obs : ∀ x∈o, ∀ p∈s,0≤b x p ∧ b x p≤1)
    (joint : ∀ v⊆s, v.card≤k →
      |(∑ x∈o,w x*(∏ p∈v,b x p))-M*(∏ p∈v,a p)|≤e) :
    |(∑ x∈o,w x*(∏ p∈s,(1-b x p)))-M*(∏ p∈s,(1-a p))| ≤
      2*M*(∑ p∈s,a p)^k/(k.factorial:ℝ) +
      e*(∑ j∈range (k+1), ((s.powersetCard j).card:ℝ)) := by
  have bound := individually s o a b w M (fun _ => e) k mz wz unit obs joint
  simpa only [sum_const,nsmul_eq_mul, ← sum_mul,mul_comm e] using bound

theorem termCount (s : Finset ι) (k : ℕ) :
    (∑ j∈range (k+1), ((s.powersetCard j).card:ℝ)) ≤ (1+(s.card:ℝ))^(k+1) := by
  have small (j) : ((s.powersetCard j).card:ℝ)≤(s.card:ℝ)^j := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_le_pow s.card j
  apply (sum_le_sum (fun j (_ : j∈range (k+1)) => small j)).trans
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ (1+(s.card:ℝ)) (k+1),pow_succ (s.card:ℝ) k]
    have e := pow_le_pow_left₀ (Nat.cast_nonneg s.card : (0:ℝ)≤s.card)
      (show (s.card:ℝ)≤1+(s.card:ℝ) by linarith) k
    have u : (s.card:ℝ)^k≤(1+(s.card:ℝ))^(k+1) := by
      rw [pow_succ]; nlinarith [mul_nonneg (pow_nonneg (show 0≤1+(s.card:ℝ) by positivity) k) (Nat.cast_nonneg s.card : (0:ℝ)≤s.card)]
    nlinarith only [ih,mul_le_mul_of_nonneg_right u (Nat.cast_nonneg s.card : (0:ℝ)≤s.card)]

end SieveObservations
#print axioms SieveObservations.individually
#print axioms SieveObservations.comparison
#print axioms SieveObservations.termCount
