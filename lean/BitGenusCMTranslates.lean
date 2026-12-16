module

public import BitGenusCMComponents

@[expose] public section

/-! A maximal component has only finitely many translates. -/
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


variable {S : Set G} {C : Finset (Set G)}

def tr (S : Set G) (z : G) := {x | x+z ∈ S}

theorem tr_add (S : Set G) (x y : G) : tr (tr S x) y = tr S (x+y) := by
  ext z
  simp only [tr,Set.mem_ofPred_eq,add_assoc,add_comm y x]

theorem tr_sub {A B : Set G} {y : G} : tr A y ⊆ B ↔ A ⊆ tr B (-y) := by
  constructor
  · intro h x hx
    exact h (show x + -y ∈ tr A y by simpa [tr] using hx)
  · intro h x hx
    have e : x+y ∈ tr B (-y) := h hx
    simpa [tr] using e

theorem Atom.inside (h : Atom U S) (c : ∀ A ∈ C, Atom U A)
    (z : G) (e : ∀ x ∈ S, ∃ A ∈ C, x ∈ tr A z) : ∃ A ∈ C, S ⊆ tr A z := by
  induction C using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := h.2.1
    simpa using e x hx
  | @insert a C ha ih =>
    have u : ∀ b ∈ C, Atom U b := fun b hb => c b (Finset.mem_insert_of_mem hb)
    have v (D : Finset (Set G)) (d : D ⊆ C) : Stable U {x | ∃ A ∈ D, x ∈ tr A z} := by
      induction D using Finset.induction_on with
      | empty =>
        intro y x _
        exact ⟨1,mem.mpr fun w hw => by simp at hw,by simp⟩
      | @insert b D _ ih =>
        have r := ((u b (d (Finset.mem_insert_self _ _))).1.shift z).union
          (ih (fun _ i => d (Finset.mem_insert_of_mem i)))
        simpa [Set.union_def,tr] using r
    have k : S ⊆ tr a z ∪ {x | ∃ A ∈ C, x ∈ tr A z} := by
      intro x hx
      simpa using e x hx
    rcases h.2.2 _ _ ((c a (Finset.mem_insert_self _ _)).1.shift z) (v C le_rfl) k with l | r
    · exact ⟨a,Finset.mem_insert_self _ _,l⟩
    · obtain ⟨b,hb,q⟩ := ih u (fun _ hx => r hx)
      exact ⟨b,Finset.mem_insert_of_mem hb,q⟩

theorem finite_translates (c : Covers U Set.univ C) :
    ∃ S, Atom U S ∧ ∀ z, tr S z ∈ C := by
  obtain ⟨a,ha,_⟩ := c.2 0 trivial
  obtain ⟨S,hS,m⟩ := Finset.exists_maximal (show C.Nonempty from ⟨a,ha⟩)
  refine ⟨S,c.1 S hS,fun z => ?_⟩
  have r (B) (h : B ∈ C) (y : G) : ∃ A ∈ C, tr B y ⊆ A := by
    have t := (c.1 B h).inside c.1 (-y) (fun x _ => c.2 (x + -y) trivial)
    exact t.imp fun _ v => ⟨v.1,tr_sub.mpr v.2⟩
  obtain ⟨A,hA,i⟩ := r S hS z
  obtain ⟨B,hB,j⟩ := r A hA (-z)
  have l := m hB ((tr_sub.mp i).trans j)
  have k := tr_sub.mp (j.trans l)
  rw [neg_neg] at k
  exact (Set.Subset.antisymm i k).symm ▸ hA
end ClosedSet

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.ClosedSet.finite_translates
