module

public import BitGenusCMHullSeparation

@[expose] public section

/-! Independent sample blocks on a finite collection of distinct curve hulls. -/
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


theorem combine {k : ℕ} (lo : Count D S (d+n) m) (hi : Count D T n k)
    (p : Form d F) (v : ∀ y ∈ S, F (D.vec y) = 0) (u : ∀ y ∈ T, F (D.vec y) ≠ 0) :
    Count D (S ∪ T) (d+n) (m+k) := by
  obtain ⟨J,i,P,c,h,w⟩ := lo
  obtain ⟨L,j,Q,t,g,b⟩ := hi
  let R : J ⊕ L → (I → K) → K := Sum.elim P (fun a X => F X * Q a X)
  refine ⟨_,inferInstance,R,by rw [Fintype.card_sum,c,t],?_,?_⟩
  · rintro (a|a)
    · exact h a
    · exact p.mul (g a)
  intro f e
  have l : ∀ i, f (.inl i) = 0 := by
    apply w (fun i => f (.inl i))
    intro x hx
    simpa [Fintype.sum_sum_type,R,v x hx] using e x (.inl hx)
  have r : ∀ i, f (.inr i) = 0 := by
    apply b (fun i => f (.inr i))
    intro x hx
    apply mul_left_cancel₀ (u x hx)
    simpa [Fintype.sum_sum_type,R,l,mul_left_comm (F (D.vec x)),Finset.mul_sum] using e x (.inr hx)
  exact Sum.rec l r

def components (D : Model W) (S : Set D.Carrier) :=
  {T | ∃ U ⊆ S, Curve D U ∧ hull D U = T}

theorem collection_rank (C : Finset (Set D.Carrier)) (sub : ↑C ⊆ components D S) :
    ∃ d : ℕ, ∀ n : ℕ, ∃ U : Set D.Carrier, U.Finite ∧ U ⊆ S ∧
      (∀ y ∈ U, ∃ T ∈ C, y ∈ T) ∧ ∃ m, C.card*n ≤ m ∧ Count D U (d+n) m := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases ne : C.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      exact ⟨0,fun n => ⟨∅,Set.finite_empty,Set.empty_subset _,by simp,0,by simp,empty _ _ _⟩⟩
    obtain ⟨A,ha,max⟩ := Finset.exists_maximal ne
    obtain ⟨V,v,c,rfl⟩ := sub ha
    let B := C.erase (hull D V)
    have ss : B ⊂ C := Finset.erase_ssubset ha
    obtain ⟨d,h⟩ := ih B ss (fun _ t => sub (ss.1 t))
    obtain ⟨e,F,p,z,x,hx,nz⟩ := exclude_all c B (fun T ht g =>
      (Finset.mem_erase.mp ht).1 (Set.Subset.antisymm (max (ss.1 ht) g) g))
      (fun T ht => by obtain ⟨Y,_,_,eq⟩ := sub (ss.1 ht);exact ⟨Y,eq⟩)
    refine ⟨e+d,fun n => ?_⟩
    obtain ⟨U,fin,t,l,m,le,lo⟩ := h (e+n)
    obtain ⟨Y,y,q⟩ := (c.many p x hx nz).exists_subset_card_eq (d+n)
    have hi : Count D (↑Y) (d+n) (d+n) := by
      rw [← q,← Fintype.card_coe]
      exact samples (Y := fun j : Y => j.val) Subtype.val_injective (fun j => j.property)
    rw [show d+(e+n) = e+(d+n) by omega] at lo
    refine ⟨U ∪ ↑Y,fin.union Y.finite_toSet,Set.union_subset t (fun _ i => v (y i).1),?_,
      m+(d+n),?_,?_⟩
    · rintro a (b|b)
      · obtain ⟨T,w,j⟩ := l a b
        exact ⟨T,ss.1 w,j⟩
      exact ⟨_,ha,subset_hull D V (y b).1⟩
    · rw [show C.card = B.card+1 by exact (Finset.card_erase_add_one ha).symm]
      nlinarith
    · rw [add_assoc]
      exact combine lo hi p (fun a b => by obtain ⟨T,w,j⟩ := l a b;exact z T w a j)
        (fun _ b => (y b).2)
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.collection_rank
