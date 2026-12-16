module

public import PrimeIntervalSupply

@[expose] public section

/-! Astra 6.2. The concrete odd smooth integers counted by the prime-product
argument, including the log-prime weights and all product multiplicities. -/
noncomputable section
namespace PrimeIntervalCount
open Finset Complex CyclicPrimeWindow PrimeFrequencyWeights RoundedPrimePhases
open PrimeTupleProducts RoundedProductSupport PrimeIntervalSupply
open scoped BigOperators Classical

def integers (y : ℕ) (X r : ℝ) : Finset ℕ := (range (⌊X*Real.exp r⌋₊+1)).filter
  (fun n : ℕ => X*Real.exp (-r)≤(n:ℝ) ∧ Odd n ∧ SmoothIntervals.smooth y n)

theorem mem_iff {y n : ℕ} {X r : ℝ} (xp : 0<X) : n∈integers y X r ↔
    X*Real.exp (-r)≤(n:ℝ) ∧ (n:ℝ)≤X*Real.exp r ∧ Odd n ∧ SmoothIntervals.smooth y n := by
  have z : 0≤X*Real.exp r := (mul_pos xp (Real.exp_pos r)).le
  simp only [integers,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff z];tauto

def logWeight {S : Finset ℕ} (w : ℝ) (p : S) := Real.log (p:ℕ)/(2*w*(p:ℕ))

theorem count {S : Finset ℕ} {M : ℕ+} {y m k : ℕ} {X r b w δ : ℝ}
    (prime : ∀p∈S,Nat.Prime p) (small : ∀p∈S,p≤y) (odd : ∀p∈S,Odd p)
    (xp : 0<X) (wp : 0<w) (bw : 0≤b+w) (dp : 0<δ) (center : (k:ℝ)*b=Real.log X)
    (size : ∀p∈S,|Real.log p-b|≤w) (room : (k:ℝ)*(w+δ)+(m:ℝ)*δ≤(M:ℕ)*δ)
    (width : ((m:ℝ)+k)*δ≤r) :
    let n := fun p : S => (rounded δ (Real.log (p:ℕ)-b):G M)
    ((m:ℝ)/(M:ℕ))/2≤weightedTuples (block M m) (logWeight w) n k →
      ((m:ℝ)/(M:ℕ))/2*(X*Real.exp (-r))≤(integers y X r).card*(k.factorial:ℝ)*((b+w)/(2*w))^k := by
  intro n mass
  have pp (p : S) : (0:ℝ)<(p:ℕ) := Nat.cast_pos.mpr (prime _ p.property).pos
  have nz (p : S) : 0≤logWeight w p := by
    unfold logWeight
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (prime _ p.property).one_lt.le)) (by positivity)
  have top (p : S) : logWeight w p*(p:ℕ)≤(b+w)/(2*w) := by
    rw [logWeight,div_mul_eq_div_div,div_mul_cancel₀ _ (pp p).ne']
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (size p p.property)).2]) (by positivity)
  have vpos := mul_pos xp (Real.exp_pos (-r))
  let V := univ.filter (fun v : T S k => 0<tent (block M m) (∑i,n (v i)))
  let values := V.image (value S)
  have support (v : T S k) (h : v∈V) := physical dp xp center prime size room width v (mem_filter.mp h).2
  have sub : values⊆integers y X r := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨a,c⟩ := support v hv
    exact (mem_iff xp).mpr ⟨a,c,PrimeTupleProducts.odd S odd v,smooth S prime small v⟩
  have c0 : 0≤(b+w)/(2*w) := div_nonneg bw (by positivity)
  have upper := distinct S (block M m) n (logWeight w) k prime nz c0 vpos top
    (fun v hv => (support v (mem_filter.mpr ⟨mem_univ v,hv⟩)).1)
  change _≤(values.card:ℝ)*k.factorial*(((b+w)/(2*w))^k/(X*Real.exp (-r))) at upper
  have h := mass.trans upper
  rw [←mul_div_assoc] at h
  have bound := (le_div_iff₀ vpos).mp h
  exact bound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card sub) (Nat.cast_nonneg k.factorial)) (pow_nonneg c0 _))

end PrimeIntervalCount
#print axioms PrimeIntervalCount.count
