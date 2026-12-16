module

public import BitGenusCMForms

@[expose] public section

/-! An elementary Noetherian argument for families of sets cut out by equations in finitely many coordinates. -/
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


def ideal (U : G → J → K) (S : Set G) : Ideal (MvPolynomial J K) :=
  ⨅ x ∈ S, RingHom.ker (eval (U x))

omit [AddCommGroup G] in
theorem mem {S : Set G} {f : MvPolynomial J K} :
    f ∈ ideal U S ↔ ∀ x ∈ S, eval (U x) f = 0 := by
  simp only [ideal,Submodule.mem_iInf,RingHom.mem_ker]

def Closed (U : G → J → K) (S : Set G) :=
  ∀ x ∉ S, ∃ f ∈ ideal U S, eval (U x) f ≠ 0

def Stable (U : G → J → K) (S : Set G) :=
  ∀ y, Closed U {x | x+y ∈ S}

theorem Stable.inter {S T : Set G} (h : Stable U S) (u : Stable U T) :
    Stable U (S ∩ T) := by
  intro y x hx
  by_cases t : x+y ∈ S
  · obtain ⟨f,e,r⟩ := u y x (fun a => hx ⟨t,a⟩)
    exact ⟨f,mem.mpr fun z hz => mem.mp e z hz.2,r⟩
  · obtain ⟨f,e,r⟩ := h y x t
    exact ⟨f,mem.mpr fun z hz => mem.mp e z hz.1,r⟩

theorem Stable.closed {S : Set G} (h : Stable U S) : Closed U S := by
  simpa using h 0

theorem Stable.shift {S : Set G} (h : Stable U S) (z : G) :
    Stable U {x | x+z ∈ S} := by
  intro y
  simpa only [Set.mem_ofPred_eq,add_assoc] using h (y+z)

theorem strict {S T : Set G} (h : Stable U S) (e : S ⊂ T) : ideal U T < ideal U S := by
  refine lt_of_le_not_ge (fun f hf => mem.mpr fun x hx => mem.mp hf x (e.1 hx)) ?_
  obtain ⟨x,hx,u⟩ := Set.exists_of_ssubset e
  obtain ⟨f,hf,z⟩ := h.closed x u
  exact fun a => z (mem.mp (a hf) x hx)

theorem descending [Finite J] (U : G → J → K) :
    WellFounded (fun S T => Stable U S ∧ S ⊂ T) := by
  have h : WellFounded ((· > ·) : Ideal (MvPolynomial J K) → _ → Prop) := wellFounded_gt
  exact Subrelation.wf (fun e => strict e.1 e.2) (InvImage.wf (ideal U) h)
end ClosedSet

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.ClosedSet.descending
