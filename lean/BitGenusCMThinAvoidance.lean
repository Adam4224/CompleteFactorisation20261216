module

public import BitGenusCMHullShift

@[expose] public section

/-! Simultaneous avoidance for translates of a set with finite generic differences. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]


namespace Incidence
variable {S B : Set G} [Infinite G]
theorem avoid (fin : B.Finite) (cov : ∀ t, t ∉ B → ∃ x ∈ S, x+t ∈ S)
    (small : ∀ t, t ∉ B → {x | x ∈ S ∧ x+t ∈ S}.Finite)
    {X : Set G} (fx : X.Finite) :
    ∃ u, u ∉ B ∧ ∀ x ∈ X, x+u ∉ S := by
  have inf : S.Infinite := by
    intro f
    apply Set.infinite_univ (α := G)
    refine (fin.union ((f.prod f).image (fun z => z.2-z.1))).subset (fun t _ => ?_)
    by_cases h : t ∈ B
    · exact .inl h
    obtain ⟨x,p,q⟩ := cov t h
    exact .inr ⟨(x,x+t),⟨p,q⟩,by simp⟩
  obtain ⟨z,hz⟩ := ((fx.prod fin).image (fun p => p.2-p.1)).exists_notMem
  have h (x) (hx : x ∈ X) : x+z ∉ B := fun e => hz ⟨(x,x+z),⟨hx,e⟩,by simp⟩
  let Z := fun x => {y | y ∈ S ∧ y+(x+z) ∈ S}
  have f : (⋃ x ∈ X, Z x).Finite := fx.biUnion (fun x hx => small _ (h x hx))
  obtain ⟨y,hy,e⟩ : ∃ y ∈ S, y ∉ (⋃ x ∈ X, Z x) ∪ (fun b => b-z) '' B := by
    by_contra! g
    exact inf ((f.union (fin.image _)).subset g)
  refine ⟨y+z,fun m => e (.inr ⟨y+z,m,by simp⟩),fun x hx k => ?_⟩
  exact e (.inl (Set.mem_biUnion hx (show y ∈ Z x from ⟨hy,by rw [add_left_comm];exact k⟩)))
end Incidence
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Incidence.avoid
