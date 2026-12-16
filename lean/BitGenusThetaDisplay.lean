module

public import BitGenusThetaAlignment
public import BitGenusThetaExtraTests

@[expose] public section

/-! A common coordinate description for comparing restricted sections.
All functions are divided by the same nonvanishing weight. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

def quadValue (j : k →+* K) (a b : k) : Option k → K
  | none => 1
  | some x => j ((x-a)*(x-b))

def branchValue (P : k → K) : Option k → K
  | none => 0
  | some x => P x

def linearValue (j : k →+* K) (a : k) : Option k → K
  | none => j (0-a)
  | some x => j (x-a)

structure Display (X : Type) {k K : Type} [Field k] [Field K] (j : k →+* K) (P : k → K) where
  q : X → Option k
  i : X → X
  W : Submodule K (X → K)
  onto : Function.Surjective q
  fibers : ∀ u v, q v = q u ↔ v = u ∨ v = i u
  invol : Function.Involutive i
  ram : ∀ x, i x = x ↔ branchValue P (q x) = 0
  small : Module.Finite K W ∧ finrank K W ≤ 7
  quad : ∀ a b c d, a ≠ b → c ≠ d →
    (fun z => quadValue j a b (q z) * quadValue j c d (q z)) ∈ W
  odd : ∀ a, P a ≠ 0 → ∃ f ∈ W, (∀ z, f (i z) = -f z) ∧
    ∀ z, f z ^ 2 = branchValue P (q z) * linearValue j a (q z)^2
  many : {a | P a ≠ 0}.Infinite
  two : (2 : K) ≠ 0

namespace Display
variable {j : k →+* K} {P : k → K} (D : Display X j P)

theorem same (z) : D.q (D.i z) = D.q z := (D.fibers z _).mpr (.inr rfl)

def plus (U : Submodule K (X → K)) (i : X → X) : Submodule K (X → K) where
  carrier := {f | f ∈ U ∧ ∀ z, f (i z) = f z}
  zero_mem' := ⟨U.zero_mem,fun _ => rfl⟩
  add_mem' := fun {_ _} h g => ⟨U.add_mem h.1 g.1,fun z => by rw [Pi.add_apply,h.2,g.2,Pi.add_apply]⟩
  smul_mem' := fun _ _ h => ⟨U.smul_mem _ h.1,fun z => by rw [Pi.smul_apply,h.2,Pi.smul_apply]⟩

def minus (U : Submodule K (X → K)) (i : X → X) : Submodule K (X → K) where
  carrier := {f | f ∈ U ∧ ∀ z, f (i z) = -f z}
  zero_mem' := ⟨U.zero_mem,fun _ => neg_zero.symm⟩
  add_mem' := fun {_ _} h g => ⟨U.add_mem h.1 g.1,fun z => by
    rw [Pi.add_apply,h.2,g.2,Pi.add_apply,neg_add]⟩
  smul_mem' := fun _ _ h => ⟨U.smul_mem _ h.1,fun z => by
    rw [Pi.smul_apply,h.2,Pi.smul_apply,smul_neg]⟩

def HasQuads (U : Submodule K (X → K)) := ∀ a b c d, a ≠ b → c ≠ d →
    (fun z => quadValue j a b (D.q z) * quadValue j c d (D.q z)) ∈ U

theorem five {U : Submodule K (X → K)} (h : D.HasQuads U) [Module.Finite K U] :
    5 ≤ finrank K U := by
  let : Infinite {a | P a ≠ 0} := D.many.to_subtype
  let t : Fin 5 ↪ k := (Fin.valEmbedding.trans (Infinite.natEmbedding {a | P a ≠ 0})).trans
    (Function.Embedding.subtype _)
  choose x e using fun i => D.onto (some (t i))
  have onto : Function.Surjective (tests U x) := by
    apply tests_onto
    intro i
    let s := i.succAbove
    have n (a b : Fin 4) (ne : a ≠ b) : t (s a) ≠ t (s b) :=
      t.injective.ne (fun e => ne (Fin.succAbove_right_injective e))
    have o (a) : t i - t (s a) ≠ 0 :=
      sub_ne_zero.mpr (t.injective.ne (i.succAbove_ne a).symm)
    refine ⟨_,h _ _ _ _ (n 0 1 (by decide)) (n 2 3 (by decide)),?_,?_⟩
    · simp only [e,quadValue]
      exact mul_ne_zero ((map_ne_zero_iff j j.injective).mpr (mul_ne_zero (o _) (o _)))
        ((map_ne_zero_iff j j.injective).mpr (mul_ne_zero (o _) (o _)))
    intro l ne
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ne
    fin_cases a <;> simp [e,quadValue,s]
  simpa using LinearMap.finrank_le_finrank_of_surjective onto

end Display
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Display.five
