module

public import BitGenusCMHullRank

@[expose] public section

/-! Only finitely many irreducible curve hulls lie in a proper hyperplane section. -/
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


theorem finitely_many [Infinite K] (r : D.Regular) (bd : Bounded W) (f : Form 1 F)
    {z : G} (nz : F (W z) ≠ 0) (sub : ∀ y ∈ S, F (D.vec y) = 0) :
    (components D S).Finite := by
  by_contra inf
  obtain ⟨C,v,k⟩ := Set.Infinite.exists_subset_card_eq inf 2049
  obtain ⟨d,g⟩ := collection_rank C v
  obtain ⟨U,t,p,_,m,l,h⟩ := g (d+1)
  have w := linear_section r bd f nz t (fun y hy => sub _ (p hy)) (by omega) h
  rw [k] at l
  omega

theorem hull_translate (r : D.Regular) (z : D.Carrier) (S : Set D.Carrier) :
    (fun x => x+z) '' hull D S = hull D ((fun x => x+z) '' S) := by
  ext x
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hull_shift r z hx
  · intro h
    refine ⟨x + -z,?_,by simp⟩
    apply hull_mono (T := S) _ (hull_shift r (-z) h)
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa using hy

theorem witnesses (r : D.Regular) (fin : FiniteCoords W)
    (z : D.Carrier) (h : {x | x ∈ S ∧ x+z ∈ S}.Infinite) :
    ∃ T ∈ components D S, (fun y => y+z) '' T ∈ components D S := by
  obtain ⟨U,t,c⟩ := select fin h
  refine ⟨hull D U,⟨U,fun _ i => (t i).1,c,rfl⟩,_,?_,c.shift r z,(hull_translate r z U).symm⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (t hy).2
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.witnesses
