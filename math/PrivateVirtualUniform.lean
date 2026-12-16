module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Astra 6.2. The finite uniform laws for separate addressed coin
books and for a coin book chosen after an independent screen. -/
noncomputable section
namespace PrivateVirtualUniform
open Finset
open scoped Classical BigOperators

def indicator (p : Prop) : ℝ := if p then 1 else 0

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  unfold indicator
  split <;> norm_num

def prob {A : Type*} [Fintype A] (p : A → Prop) : ℝ :=
  (∑ x : A,indicator (p x))/(Fintype.card A:ℝ)

theorem prob_card {A : Type*} [Fintype A] (p : A → Prop) :
    prob p=(((univ : Finset A).filter p).card:ℝ)/Fintype.card A := by
  have h : (∑ x : A,indicator (p x)) = (((univ : Finset A).filter p).card:ℝ) := by
    simp only [indicator,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [prob,h]

theorem prob_transfer_le {A : Type*} {x y : Fintype A} {p : A→Prop} {r : ℝ}
    (h : @prob A x p≤r) : @prob A y p≤r := by
  cases Subsingleton.elim x y
  exact h

theorem prob_false (A : Type*) [Fintype A] : prob (fun _ : A=>False)=0 := by
  simp [prob,indicator]

theorem prob_le_card_data {A : Type*} [Fintype A] (p : A→Prop) (S : Finset A)
    (same : ∀ a,a∈S ↔ p a) {b : ℝ} (h : (S.card:ℝ)/Fintype.card A≤b) : prob p≤b := by
  have e : ((univ : Finset A).filter p)=S := by
    ext a
    simp only [mem_filter,mem_univ,true_and,same]
  unfold prob
  have value : (∑ a : A,indicator (p a))=(S.card:ℝ) := by
    rw [←e]
    simp only [indicator,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [value]
  exact h

theorem prob_mono {A : Type*} [Fintype A] {p q : A→Prop} (h : ∀ a,p a→q a) :
    prob p≤prob q := by
  simp only [prob_card]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩)))
    (Nat.cast_nonneg _)

theorem prob_nonnegative {A : Type*} [Fintype A] (p : A→Prop) : 0≤prob p := by
  rw [prob_card]
  positivity

theorem prob_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (p : B→Prop) :
    prob (fun a => p (e a)) = prob p := by
  unfold prob
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e (fun a => indicator (p (e a))) (fun b => indicator (p b)) (fun _=>rfl)

theorem prob_prod {A B : Type*} [Fintype A] [Fintype B] (p : A→B→Prop) :
    prob (fun ab : A×B => p ab.1 ab.2)= (∑ a : A,prob (p a))/(Fintype.card A:ℝ) := by
  unfold prob
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,←Finset.sum_div,div_div,mul_comm]

theorem prob_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (p : A→Prop) :
    prob (fun ab : A×B => p ab.1)=prob p := by
  rw [prob_prod (fun a (_ : B) => p a)]
  unfold prob
  have live : (Fintype.card B:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card B:ℝ),mul_div_cancel_right₀ _ live]

theorem prob_pi_at {I : Type*} [Fintype I] {A : I→Type*}
    [∀ i,Fintype (A i)] [∀i,Nonempty (A i)] (i : I) (p : A i→Prop) :
    prob (fun f : ∀ j,A j => p (f i))=prob p := by
  let e : (∀ j,A j) ≃ A i × (∀ j : {j // j≠i}, A j.val) := Equiv.piSplitAt i A
  have first : (fun f : ∀ j,A j => p (f i)) = fun f => p (e f).1 := rfl
  rw [first]
  exact (prob_equiv e (fun ab => p ab.1)).trans (prob_fst p)

theorem prob_union {A I : Type*} [Fintype A] [Fintype I] (p : I→A→Prop) :
    prob (fun a => ∃i,p i a) ≤ ∑ i,prob (p i) := by
  unfold prob
  rw [←Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  by_cases hp : ∃i,p i a
  · obtain ⟨i,hi⟩ := hp
    have he : indicator (∃i,p i a)=indicator (p i a) := by
      simp [indicator,hi,show ∃j,p j a from ⟨i,hi⟩]
    rw [he]
    exact single_le_sum (f:=fun j => indicator (p j a))
      (fun j _ => indicator_nonneg (p j a)) (mem_univ i)
  · rw [indicator,if_neg hp]
    exact sum_nonneg (fun j _ => indicator_nonneg (p j a))

theorem prob_or {A : Type*} [Fintype A] (p q : A→Prop) :
    prob (fun a=>p a∨q a)≤prob p+prob q := by
  unfold prob
  rw [←add_div,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a _
  by_cases h : p a <;> by_cases j : q a <;> simp [indicator,h,j]

theorem avg_mono {A : Type*} [Fintype A] {f g : A→ℝ} (h : ∀ a,f a≤g a) :
    (∑ a,f a)/(Fintype.card A:ℝ)≤(∑ a,g a)/(Fintype.card A:ℝ) :=
  div_le_div_of_nonneg_right (sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem avg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    (∑ _a : A,c)/(Fintype.card A:ℝ)=c := by
  have live : (Fintype.card A:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_comm (Fintype.card A:ℝ),mul_div_cancel_right₀ _ live]

end PrivateVirtualUniform
