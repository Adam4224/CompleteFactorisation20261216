module

public import PrivateVirtualUniform

@[expose] public section

/-! Astra 6.2. Two orders of drawing independent finite tapes
produce the same averaged event probability. -/
noncomputable section
namespace PrivateVirtualUniform
open Finset
open scoped Classical BigOperators

theorem average_swap {A B : Type*} [Fintype A] [Fintype B] (f : A→B→Prop) :
    (∑ a : A,prob (f a))/(Fintype.card A:ℝ) =
      (∑ b : B,prob (fun a => f a b))/(Fintype.card B:ℝ) := by
  calc
    _ = prob (fun x : A×B => f x.1 x.2) := (prob_prod f).symm
    _ = prob (fun x : B×A => f x.2 x.1) := prob_equiv (Equiv.prodComm A B) (fun x => f x.2 x.1)
    _ = _ := prob_prod (fun b a => f a b)

theorem average_of_section_bounds {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (f : A→B→Prop) (r : ℝ) (sectionBound : ∀ b,prob (fun a => f a b)≤r) :
    (∑ a : A,prob (f a)/(Fintype.card A:ℝ)) ≤ r := by
  rw [←Finset.sum_div,average_swap]
  exact (avg_mono sectionBound).trans_eq (avg_const r)

theorem extend_average {A T : Type*} [Fintype A] [Fintype T] (w : T→ℝ)
    (total : (∑ r,w r)=1) (m f : A→ℝ) :
    ∑ coins : A × T,(m coins.1*w coins.2)*f coins.1 = ∑ a : A,m a*f a := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  change (∑ r : T,(m a*w r)*f a)=m a*f a
  rw [←sum_mul,←mul_sum,total,mul_one]

end PrivateVirtualUniform
