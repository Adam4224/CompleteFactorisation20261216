module

public import BitGenusCMLinearSection

@[expose] public section

/-! A maximal curve hull in a finite family can be separated from the others by a single form. -/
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


theorem subset_hull (D : Model W) (S : Set D.Carrier) : S ⊆ hull D S :=
  fun x hx _ _ _ v => v x hx

theorem hull_le (h : S ⊆ hull D T) : hull D S ⊆ hull D T :=
  fun _ v _ _ u g => v u fun _ hx => h hx u g

theorem hull_mono (h : S ⊆ T) : hull D S ⊆ hull D T :=
  hull_le (h.trans (subset_hull _ _))

theorem exclude (h : ¬hull D S ⊆ T) (t : ∃ U, hull D U = T) :
    ∃ d F, Form d F ∧ (∀ y ∈ T, F (D.vec y) = 0) ∧ ∃ x ∈ S, F (D.vec x) ≠ 0 := by
  obtain ⟨U,rfl⟩ := t
  have b : ¬S ⊆ hull D U := fun e => h (hull_le e)
  obtain ⟨x,hx,u⟩ := Set.not_subset.mp b
  unfold hull at u
  simp only [Set.mem_ofPred_eq] at u
  push Not at u
  obtain ⟨d,F,p,g,v⟩ := u
  exact ⟨_,_,p,fun y hy => hy p g,x,hx,v⟩

theorem exclude_all (c : Curve D S) (C : Finset (Set D.Carrier))
    (small : ∀ T ∈ C, ¬hull D S ⊆ T) (t : ∀ T ∈ C, ∃ U, hull D U = T) :
    ∃ d F, Form d F ∧ (∀ T ∈ C, ∀ y ∈ T, F (D.vec y) = 0) ∧ ∃ x ∈ S, F (D.vec x) ≠ 0 := by
  induction C using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := c.1.nonempty
    exact ⟨_,_,.const 1,by simp,x,hx,one_ne_zero⟩
  | @insert T C ne ih =>
    obtain ⟨d,F,u,g,x,hx,nz⟩ := ih (fun V h => small V (Finset.mem_insert_of_mem h))
      (fun V h => t V (Finset.mem_insert_of_mem h))
    obtain ⟨e,H,v,b,y,hy,ne⟩ := exclude (small T (Finset.mem_insert_self _ _)) (t T (Finset.mem_insert_self _ _))
    obtain ⟨z,hz,w⟩ := ((c.many u x hx nz).sdiff (c.2 v y hy ne)).nonempty
    refine ⟨_,_,u.mul v,?_,z,hz.1,mul_ne_zero hz.2 (fun f => w ⟨hz.1,f⟩)⟩
    intro V h a ha
    rcases Finset.mem_insert.mp h with rfl|h
    · rw [b a ha,mul_zero]
    · rw [g V h a ha,zero_mul]
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.exclude_all
