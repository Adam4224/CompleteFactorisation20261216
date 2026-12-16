module

public import BitGenusThetaEvenSpace

@[expose] public section

/-! Three points on the orbit curve determine a linear form and five
determine an even quadratic form. The tests include the centre. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]

def tests {n : ℕ} (U : Submodule K (X → K)) (x : Fin n → X) :
    U →ₗ[K] (Fin n → K) where
  toFun f i := f.val (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tests_onto {n : ℕ} (U : Submodule K (X → K)) (x : Fin n → X)
    (h : ∀ i, ∃ f ∈ U, f (x i) ≠ 0 ∧ ∀ j, j ≠ i → f (x j) = 0) :
    Function.Surjective (tests U x) := by
  choose f mem ne v using h
  intro y
  let g : Fin n → U := fun i => ⟨f i,mem i⟩
  refine ⟨∑ i, (y i / f i (x i)) • g i,?_⟩
  rw [map_sum]
  funext j
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · exact div_mul_cancel₀ _ (ne j)
  · intro i _ hij
    change _ * f i (x j) = 0
    rw [v _ _ (Ne.symm hij),mul_zero]
  · simp

theorem tests_zero {n : ℕ} (U : Submodule K (X → K)) [Module.Finite K U]
    (dim : finrank K U ≤ n) (x : Fin n → X) (h : Function.Surjective (tests U x))
    {f : X → K} (m : f ∈ U) (z : ∀ i, f (x i) = 0) : f = 0 := by
  have low := LinearMap.finrank_le_finrank_of_surjective h
  have eq : finrank K U = finrank K (Fin n → K) :=
    le_antisymm (by rw [finrank_fin_fun]; exact dim) low
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr h
  have e : (⟨f,m⟩ : U) = 0 := inj ((funext z).trans (map_zero (tests U x)).symm)
  exact congrArg Subtype.val e

structure Net (q : X → Option k) (K : Type) [Field K] where
  V : Submodule K (X → K)
  E : Submodule K (X → K)
  small : Module.Finite K V ∧ finrank K V ≤ 3
  even : Module.Finite K E ∧ finrank K E ≤ 5
  mul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ E
  chord : ∀ i j : Option k, i ≠ j → ∃ f ∈ V, ∀ x, f x = 0 ↔ q x = i ∨ q x = j

namespace Net
omit [Field k]
variable {q : X → Option k} (N : Net q K)

theorem three_tests (x : Fin 3 → X) (inj : Function.Injective (q ∘ x)) :
    Function.Surjective (tests N.V x) := by
  apply tests_onto
  intro i
  let p := i.succAbove
  have ne : q (x (p 0)) ≠ q (x (p 1)) :=
    fun e => absurd (Fin.succAbove_right_injective (inj e)) (by decide)
  obtain ⟨f,hf,h⟩ := N.chord _ _ ne
  refine ⟨f,hf,fun e => ?_,fun j ji => ?_⟩
  · rcases (h _).mp e with a|a
    · exact i.succAbove_ne 0 (inj a.symm)
    · exact i.succAbove_ne 1 (inj a.symm)
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ji
  rw [h]
  fin_cases l
  · exact .inl rfl
  · exact .inr rfl

theorem five_tests (x : Fin 5 → X) (inj : Function.Injective (q ∘ x)) :
    Function.Surjective (tests N.E x) := by
  apply tests_onto
  intro i
  let p := i.succAbove
  have ne (a b : Fin 4) (h : a ≠ b) : q (x (p a)) ≠ q (x (p b)) :=
    fun e => h (Fin.succAbove_right_injective (inj e))
  have diff (a : Fin 4) : q (x i) ≠ q (x (p a)) := fun e => i.succAbove_ne a (inj e.symm)
  obtain ⟨f,hf,h⟩ := N.chord _ _ (ne 0 1 (by decide))
  obtain ⟨g,hg,u⟩ := N.chord _ _ (ne 2 3 (by decide))
  refine ⟨f*g,N.mul f hf g hg,?_,fun j ji => ?_⟩
  · simp only [Pi.mul_apply,ne_eq,mul_eq_zero,h,u,diff,or_self,not_false_eq_true]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ji
  rw [Pi.mul_apply,mul_eq_zero,h,u]
  fin_cases l
  · exact .inl (.inl rfl)
  · exact .inl (.inr rfl)
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem three (x : Fin 3 → X) (inj : Function.Injective (q ∘ x)) {f : X → K}
    (hf : f ∈ N.V) (h : ∀ i, f (x i) = 0) : f = 0 :=
  let := N.small.1
  tests_zero _ N.small.2 x (N.three_tests x inj) hf h

theorem five (x : Fin 5 → X) (inj : Function.Injective (q ∘ x)) {f : X → K}
    (hf : f ∈ N.E) (h : ∀ i, f (x i) = 0) : f = 0 :=
  let := N.even.1
  tests_zero _ N.even.2 x (N.five_tests x inj) hf h

end Net
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Net.five
