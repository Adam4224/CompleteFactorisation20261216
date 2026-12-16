module

public import BitGenusCMZariski

@[expose] public section

/-! Finite decomposition into irreducible closed subsets, allowing arbitrary shifts of the coordinates. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

variable {J : Type} {U : G → J → K}
namespace ClosedSet
open MvPolynomial


variable {S T : Set G}
theorem Stable.union (h : Stable U S) (u : Stable U T) :
    Stable U (S ∪ T) := by
  intro y x hx
  obtain ⟨f,hf,r⟩ := h y x (fun a => hx (Or.inl a))
  obtain ⟨g,hg,t⟩ := u y x (fun a => hx (Or.inr a))
  refine ⟨f*g,mem.mpr fun z hz => ?_,by rw [map_mul]; exact mul_ne_zero r t⟩
  rw [map_mul]
  exact hz.elim (fun a => mul_eq_zero_of_left (mem.mp hf z a) _)
    (fun a => mul_eq_zero_of_right _ (mem.mp hg z a))

def Atom (U : G → J → K) (S : Set G) :=
  Stable U S ∧ S.Nonempty ∧ ∀ A B, Stable U A → Stable U B → S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

def Covers (U : G → J → K) (S : Set G) (C : Finset (Set G)) :=
  (∀ A ∈ C, Atom U A) ∧ ∀ x ∈ S, ∃ A ∈ C, x ∈ A

theorem decomposition [Finite J] (s : Stable U S) : ∃ C, Covers U S C := by
  induction S using (descending U).induction with
  | h S ih =>
    by_cases ne : S.Nonempty
    · by_cases h : Atom U S
      · exact ⟨{S},by simpa [Covers] using And.intro h (show ∀ x ∈ S, x ∈ S from fun _ a => a)⟩
      have bad : ¬ ∀ A B, Stable U A → Stable U B → S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B :=
        fun a => h ⟨s,ne,a⟩
      push Not at bad
      obtain ⟨A,B,a,b,e,i,j⟩ := bad
      obtain ⟨C,u,v⟩ := ih (S ∩ A)
        ⟨s.inter a,Set.inter_subset_left,fun r => i (r.trans Set.inter_subset_right)⟩ (s.inter a)
      obtain ⟨D,w,z⟩ := ih (S ∩ B)
        ⟨s.inter b,Set.inter_subset_left,fun r => j (r.trans Set.inter_subset_right)⟩ (s.inter b)
      refine ⟨C ∪ D,fun X hX => (Finset.mem_union.mp hX).elim (u X) (w X),fun x hx => ?_⟩
      rcases e hx with l | r
      · obtain ⟨Y,hY,f⟩ := v x ⟨hx,l⟩
        exact ⟨Y,Finset.mem_union_left _ hY,f⟩
      · obtain ⟨Y,hY,f⟩ := z x ⟨hx,r⟩
        exact ⟨Y,Finset.mem_union_right _ hY,f⟩
    · exact ⟨∅,by simp,fun x hx => (ne ⟨x,hx⟩).elim⟩
end ClosedSet

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.ClosedSet.decomposition
