module

public import BitGenusCMFinitelyMany

@[expose] public section

/-! Infinitely many bad differences force an infinite subgroup preserving a curve. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace HomRing
open Filtered
variable {W : G → I → K} {D : Model W} {S T : Set D.Carrier} {F H : (I → K) → K}
  {d e n m : ℕ} {Z : Type} [Fintype Z]

variable {A : Type} [AddCommGroup A] (j : A →+ D.Carrier)


def stabilizer (T : Set D.Carrier) : AddSubgroup A where
  carrier := {a | ∀ y, y+j a ∈ T ↔ y ∈ T}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb y
    rw [map_add,← add_assoc,hb,ha]
  neg_mem' := by
    intro a h y
    rw [← h (y + j (-a)),add_assoc,← map_add,neg_add_cancel,map_zero,add_zero]

theorem difference {a b : A} {U : Set D.Carrier}
    (v : (fun y => y+j a) '' T = U) (w : (fun y => y+j b) '' T = U) :
    a-b ∈ stabilizer j T := by
  intro x
  have f (z : A) (h : (fun y => y+j z) '' T = U) (y : D.Carrier) : y+j z ∈ U ↔ y ∈ T := by
    rw [← h]
    exact (show Function.Injective (fun y => y+j z) from fun _ _ e => add_right_cancel e).mem_set_image
  rw [← f b w,add_assoc,← map_add,sub_add_cancel,f a v]

theorem stabilizer_infinite (r : D.Regular) (f : FiniteCoords W)
    (small : (components D S).Finite)
    (inf : {a | {x | x ∈ S ∧ x+j a ∈ S}.Infinite}.Infinite) :
    ∃ T ∈ components D S, Infinite (stabilizer j T) := by
  by_contra! h
  let B (p : Set D.Carrier × Set D.Carrier) := {a | (fun y => y+j a) '' p.1 = p.2}
  have t (p) (hp : p ∈ components D S ×ˢ components D S) : (B p).Finite := by
    let := h _ hp.1
    by_cases e : (B p).Nonempty
    · obtain ⟨b,hb⟩ := e
      exact (Set.finite_range (fun u : stabilizer j p.1 => u.val+b)).subset
        (fun a ha => ⟨⟨a-b,difference j ha hb⟩,sub_add_cancel _ _⟩)
    exact Set.finite_empty.subset fun a ha => False.elim (e ⟨a,ha⟩)
  apply inf
  apply ((small.prod small).biUnion t).subset
  intro a ha
  obtain ⟨T,p,q⟩ := witnesses r f (j a) ha
  exact Set.mem_biUnion (x := (T,(fun y => y+j a) '' T)) ⟨p,q⟩ rfl
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.stabilizer_infinite
