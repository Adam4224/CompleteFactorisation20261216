module

public import FairStoppedSuffix
public import PrivateVirtualUniform

@[expose] public section

/-! Weighted finite-product projection and fair-reader substitution. -/
noncomputable section
namespace ReachedProductMeanDraft

open FairStoppedSuffix FairStoppedSuffix.Reader
open scoped BigOperators

def avg {A : Type*} [Fintype A] (pay : A → ℝ) : ℝ :=
  (∑ a, pay a) / (Fintype.card A : ℝ)

theorem avg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (pay : B → ℝ) :
    avg (fun a => pay (e a)) = avg pay := by
  unfold avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e (fun a => pay (e a)) pay (fun _ => rfl)

theorem avg_prod {A B : Type*} [Fintype A] [Fintype B] (pay : A → B → ℝ) :
    avg (fun z : A × B => pay z.1 z.2) = avg (fun a => avg (pay a)) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

theorem avg_const (A : Type*) [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have card : (Fintype.card A:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [avg, Finset.sum_const, nsmul_eq_mul, card]

theorem avg_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (pay : A → ℝ) :
    avg (fun z : A × B => pay z.1) = avg pay := by
  rw [avg_prod (fun a (_ : B) => pay a)]
  simp only [avg_const]

theorem avg_pi_at {A : Type*} [Fintype A] [DecidableEq A] {K : A → Type*}
    [∀ a, Fintype (K a)] [∀ a, Nonempty (K a)] (a : A) (pay : K a → ℝ) :
    avg (fun f : ∀ a, K a => pay (f a)) = avg pay := by
  let e : (∀ a, K a) ≃ K a × (∀ b : {b // b ≠ a}, K b.val) := Equiv.piSplitAt a K
  have same (f : ∀ a, K a) : pay (f a) = pay (e f).1 := rfl
  simp_rw [same]
  exact (avg_equiv e (fun z => pay z.1)).trans (avg_fst pay)

/-- One branch's second sampler can depend on the first sampler's full result.
The equality is for every weight on their joint returned values. -/
theorem adaptive {A B U V : Type*} [Fintype A] [Fintype B]
    (base : A → U) (fast : U → B → V) (r : Reader U) (s : U → Reader V)
    (baseLaw : ∀ g : U → ℝ, r.mean g = avg (fun a => g (base a)))
    (fastLaw : ∀ u, ∀ g : V → ℝ, (s u).mean g = avg (fun b => g (fast u b)))
    (pay : U → V → ℝ) :
    (r.bind fun u => (s u).bind fun v => .done (u,v)).mean (fun z => pay z.1 z.2) =
      avg (fun z : A × B => pay (base z.1) (fast (base z.1) z.2)) := by
  simp only [mean_bind, mean]
  rw [baseLaw, avg_prod (fun a b => pay (base a) (fast (base a) b))]
  congr 1
  funext a
  exact fastLaw (base a) (pay (base a))

end ReachedProductMeanDraft

set_option linter.hashCommand false in
#print axioms ReachedProductMeanDraft.adaptive
