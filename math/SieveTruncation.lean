module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. Two-sided finite sieve truncation with growing order and an
explicit factorial remainder, valid for arbitrarily dependent hit indicators. -/
namespace SieveTruncation
open Finset
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

noncomputable def elem (s : Finset ι) (a : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ v∈s.powersetCard k, ∏ p∈v,a p

theorem elemZero (s : Finset ι) (a : ι → ℝ) : elem s a 0=1 := by simp [elem]

theorem elemEmpty (a : ι → ℝ) (k : ℕ) : elem ∅ a (k+1)=0 := by
  have he : (∅:Finset ι).powersetCard (k+1)=∅ := powersetCard_eq_empty.mpr (by simp)
  simp [elem,he]

theorem elemInsert (s : Finset ι) (a : ι → ℝ) {p : ι} (pn : p∉s) (k : ℕ) :
    elem (insert p s) a (k+1) = elem s a (k+1) + a p*elem s a k := by
  classical
  have miss (v : Finset ι) (hv : v∈s.powersetCard k) : p∉v :=
    fun h => pn ((mem_powersetCard.mp hv).1 h)
  have dis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert p)) := by
    apply disjoint_left.mpr
    rintro v h1 h2
    obtain ⟨u,_,rfl⟩ := mem_image.mp h2
    exact pn ((mem_powersetCard.mp h1).1 (mem_insert_self p u))
  rw [elem,powersetCard_succ_insert pn,sum_union dis]
  congr 1
  rw [sum_image]
  · rw [elem,mul_sum]
    exact sum_congr rfl fun v hv => prod_insert (miss v hv)
  · intro v hv w hw eq
    have same := congrArg (fun t : Finset ι => t.erase p) eq
    simpa [miss v hv,miss w hw] using same

noncomputable def partialSum (s : Finset ι) (a : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j∈range k, (-1:ℝ)^j*elem s a j

theorem partialSucc (s : Finset ι) (a : ι → ℝ) (k : ℕ) :
    partialSum s a (k+1)=partialSum s a k + (-1:ℝ)^k*elem s a k :=
  sum_range_succ _ _

theorem partialInsert (s : Finset ι) (a : ι → ℝ) {p : ι} (pn : p∉s) (k : ℕ) :
    partialSum (insert p s) a (k+1) = partialSum s a (k+1) - a p*partialSum s a k := by
  induction k with
  | zero => simp [partialSum,elemZero]
  | succ k ih =>
    rw [partialSucc (insert p s) a (k+1),ih,elemInsert s a pn k,partialSucc s a (k+1)]
    rw [partialSucc s a k,pow_succ]
    ring

noncomputable def remainder (s : Finset ι) (a : ι → ℝ) (k : ℕ) :=
  (-1:ℝ)^k * ((∏ p∈s, (1-a p))-partialSum s a k)

theorem remainderInsert (s : Finset ι) (a : ι → ℝ) {p : ι} (pn : p∉s) (k : ℕ) :
    remainder (insert p s) a (k+1) = remainder s a (k+1) + a p*remainder s a k := by
  simp only [remainder,prod_insert pn,partialInsert s a pn k,pow_succ]; ring

theorem remainderBounds (s : Finset ι) (a : ι → ℝ) (unit : ∀ p∈s, 0≤a p ∧ a p≤1) (k : ℕ) :
    0≤remainder s a k ∧ remainder s a k≤elem s a k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [remainder,partialSum,elemZero]
    | succ k =>
      have ee (j : ℕ) : elem (∅:Finset ι) a (j+1)=0 := elemEmpty a j
      have part (v : ℕ) : partialSum (∅:Finset ι) a (v+1)=1 := by
        induction v with
        | zero => simp [partialSum,elemZero]
        | succ j ih => rw [partialSucc,ih,ee]; ring
      simp [remainder,part,ee]
  | @insert p s pn ih =>
    have localUnit (j) (hj : j∈s) := unit j (mem_insert_of_mem hj)
    have pp := unit p (mem_insert_self p s)
    cases k with
    | zero =>
      simp only [remainder,pow_zero,partialSum,range_zero,sum_empty,sub_zero,one_mul,elemZero]
      constructor
      · exact prod_nonneg fun j hj => sub_nonneg.mpr (unit j hj).2
      · calc
          _ ≤ ∏ _j∈insert p s, (1:ℝ) := prod_le_prod₀ (fun j hj => sub_nonneg.mpr (unit j hj).2)
              (fun j hj => sub_le_self _ (unit j hj).1)
          _ = 1 := by simp
    | succ j =>
      rw [remainderInsert s a pn,elemInsert s a pn]
      obtain ⟨p0,p1⟩ := ih localUnit (j+1)
      obtain ⟨q0,q1⟩ := ih localUnit j
      exact ⟨add_nonneg p0 (mul_nonneg pp.1 q0),add_le_add p1 (mul_le_mul_of_nonneg_left q1 pp.1)⟩

theorem truncation (s : Finset ι) (a : ι → ℝ) (unit : ∀ p∈s, 0≤a p ∧ a p≤1) (k : ℕ) :
    |(∏ p∈s,(1-a p))-partialSum s a k|≤elem s a k := by
  have h := remainderBounds s a unit k
  have norm := abs_of_nonneg h.1
  simp only [remainder,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at norm
  exact norm.trans_le h.2

theorem tangentPower (a b : ℝ) (az : 0≤a) (bz : 0≤b) (k : ℕ) :
    a^(k+1)+((k+1:ℕ):ℝ)*a^k*b≤(a+b)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have m := mul_le_mul_of_nonneg_right ih (add_nonneg az bz)
    rw [pow_succ (a+b) (k+1)]
    have extra := mul_nonneg (mul_nonneg (show 0≤((k+1:ℕ):ℝ) by positivity) (pow_nonneg az k)) (sq_nonneg b)
    simp only [Nat.cast_succ,pow_succ a] at m extra ⊢
    nlinarith only [m,extra]

/-- The ordered-product bound retains the factorial, including for growing k. -/
theorem factorialBound (s : Finset ι) (a : ι → ℝ) (nn : ∀ p∈s,0≤a p) (k : ℕ) :
    (k.factorial:ℝ)*elem s a k ≤ (∑ p∈s,a p)^k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [elemZero]
    | succ k => simp [elemEmpty]
  | @insert p s pn ih =>
    have pp := nn p (mem_insert_self p s)
    have nz (j) (hj : j∈s) := nn j (mem_insert_of_mem hj)
    cases k with
    | zero => simp [elemZero]
    | succ k =>
      rw [elemInsert s a pn k,sum_insert pn]
      have q := ih nz (k+1)
      have r := mul_le_mul_of_nonneg_left (ih nz k)
        (mul_nonneg (show 0≤((k+1:ℕ):ℝ) by positivity) pp)
      have t := tangentPower (∑ i∈s,a i) (a p) (sum_nonneg nz) pp k
      rw [add_comm (a p)]
      rw [Nat.factorial_succ,Nat.cast_mul] at q ⊢
      nlinarith only [q,r,t]

end SieveTruncation
#print axioms SieveTruncation.truncation
#print axioms SieveTruncation.factorialBound
