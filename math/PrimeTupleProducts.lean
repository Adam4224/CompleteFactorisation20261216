module

public import CyclicPrimeWindow
public import SmoothIntervals
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Astra 6.2. Counting distinct smooth integers from the weighted prime
tuples. Repetition of a prime is allowed. -/
noncomputable section
namespace PrimeTupleProducts
open Finset CyclicPrimeWindow
open scoped BigOperators Classical

variable (S : Finset ℕ)
abbrev T (k : ℕ) := Fin k→S
def value {k : ℕ} (v : T S k) := ∏i,(v i:ℕ)
def entries {k : ℕ} (v : T S k) := List.ofFn (fun i => (v i:ℕ))
theorem entriesInj {k : ℕ} : Function.Injective (entries S (k := k)) := by
  intro a b eq
  have h := List.ofFn_injective eq
  funext i;exact Subtype.ext (congrFun h i)

theorem fibreBound (prime : ∀p∈S,Nat.Prime p) (k x : ℕ) :
    (univ.filter (fun v : T S k => value S v=x)).card≤k.factorial := by
  let V := univ.filter (fun v : T S k => value S v=x)
  by_cases empty : V=∅
  · change V.card≤_;simp [empty]
  · obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have perm (t : T S k) (ht : t∈V) : (entries S t).Perm x.primeFactorsList := by
      apply Nat.primeFactorsList_unique
      · exact (List.prod_ofFn (f := fun i => (t i:ℕ))).trans (mem_filter.mp ht).2
      · exact List.forall_mem_ofFn_iff.mpr (fun i => prime (t i) (t i).property)
    apply (card_le_card_of_injOn (entries S) (t := x.primeFactorsList.permutations.toFinset)
      (fun t ht => List.mem_toFinset.mpr (List.mem_permutations.mpr (perm t ht)))
      (fun a _ b _ e => entriesInj S e)).trans
    apply (List.toFinset_card_le _).trans
    rw [List.length_permutations,←(perm v hv).length_eq]
    simp [entries]

theorem weightBound (k : ℕ) (w : S→ℝ) {C : ℝ} (nonneg : ∀p,0≤w p)
    (unit : ∀p,w p*(p:ℕ)≤C) (v : T S k) :
    (∏i,w (v i))*(value S v:ℝ)≤C^k := by
  unfold value;push_cast
  rw [←prod_mul_distrib]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s := univ) (fun i _ => mul_nonneg (nonneg (v i)) (Nat.cast_nonneg _)) (fun i _ => unit (v i))

theorem smooth (prime : ∀p∈S,Nat.Prime p) {y : ℕ} (small : ∀p∈S,p≤y) {k : ℕ} (v : T S k) :
    SmoothIntervals.smooth y (value S v) := by
  apply Nat.mem_smoothNumbers'.mpr
  intro p hp hd
  obtain ⟨i,_,d⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (v i:ℕ))).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (prime _ (v i).property)).mp d
  exact Nat.lt_succ_of_le (eq ▸ small (v i) (v i).property)

theorem odd {k : ℕ} (all : ∀p∈S,Odd p) (v : T S k) : Odd (value S v) := by
  exact Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun i _ => all _ (v i).property)

theorem testBound (w : S→ℝ) (k : ℕ) (test : T S k→ℝ) (testRange : ∀v,0≤test v ∧ test v≤1)
    (prime : ∀p∈S,Nat.Prime p) (nonneg : ∀p,0≤w p) {C lo : ℝ}
    (cz : 0≤C) (lp : 0<lo) (unit : ∀p,w p*(p:ℕ)≤C)
    (range : ∀v : T S k,0<test v → lo≤value S v) :
    let V := univ.filter (fun v : T S k => 0<test v)
    let values := V.image (value S)
    (∑v : T S k,(∏i,w (v i))*test v) ≤ (values.card:ℝ)*k.factorial*(C^k/lo) := by
  intro V values
  let f := fun v : T S k => (∏i,w (v i))*test v
  have pz : 0≤C^k/lo := div_nonneg (pow_nonneg cz _) lp.le
  have cap (v : T S k) (hv : v∈V) : f v≤C^k/lo := by
    have wz := prod_nonneg (s := univ) (fun i _ => nonneg (v i))
    have a : f v≤∏i,w (v i) := by
      exact (mul_le_mul_of_nonneg_left (testRange v).2 wz).trans_eq (mul_one _)
    apply a.trans ((le_div_iff₀ lp).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (range v (mem_filter.mp hv).2) wz).trans (weightBound S k w nonneg unit v)
  have all : (∑v : T S k,(∏i,w (v i))*test v)=∑v∈V,f v := by
    apply (sum_subset (filter_subset _ _) _).symm
    intro v _ miss
    have u : test v=0 := le_antisymm (le_of_not_gt (fun h =>
      miss (mem_filter.mpr ⟨mem_univ _,h⟩))) (testRange v).1
    simp [f,u]
  rw [all,←sum_fiberwise_of_maps_to (g := value S) (t := values) (fun v hv => mem_image_of_mem _ hv)]
  have per (x) (_ : x∈values) :
      (∑v∈V.filter (fun v => value S v=x),f v)≤(k.factorial:ℝ)*(C^k/lo) := by
    have sub : V.filter (fun v => value S v=x)⊆univ.filter (fun v => value S v=x) :=
      filter_subset_filter _ (subset_univ _)
    have cnt := (card_le_card sub).trans (fibreBound S prime k x)
    apply (sum_le_sum (fun v hv => cap v (mem_filter.mp hv).1)).trans
    simp only [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) pz
  apply (sum_le_sum per).trans_eq
  simp only [sum_const,nsmul_eq_mul,mul_assoc]

/-- The positivity mask can be an arbitrary actual cyclic interval. Its
support is subsequently localized to the log interval by the rounding bound. -/
theorem distinct {M : ℕ+} (A : Finset (G M)) (n : S→G M) (w : S→ℝ) (k : ℕ)
    (prime : ∀p∈S,Nat.Prime p) (nonneg : ∀p,0≤w p) {C lo : ℝ}
    (cz : 0≤C) (lp : 0<lo) (unit : ∀p,w p*(p:ℕ)≤C)
    (range : ∀v : T S k,0<tent A (∑i,n (v i)) → lo≤value S v) :
    let V := univ.filter (fun v : T S k => 0<tent A (∑i,n (v i)))
    let values := V.image (value S)
    weightedTuples A w n k ≤ (values.card:ℝ)*k.factorial*(C^k/lo) :=
  testBound S w k (fun v => tent A (∑i,n (v i))) (fun v => tentBound A (∑i,n (v i))) prime nonneg cz lp unit range

end PrimeTupleProducts
#print axioms PrimeTupleProducts.fibreBound
#print axioms PrimeTupleProducts.smooth
#print axioms PrimeTupleProducts.distinct
