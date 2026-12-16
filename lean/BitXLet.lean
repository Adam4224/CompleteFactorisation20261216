module

public import BitXRealize

@[expose] public section

/-! A local definition has its actual value when checking the body.
The evaluation code binds that value once. No generalization over
ill-typed replacements for a dependent local definition is required. -/
namespace BitXCode
universe u v

theorem let_rule {α : Sort u} {β : Sort v} (R : Rel α) (S : Rel β)
    (x : α) (y : β) (c d ρ : T)
    (hx : Realizes R x c ρ)
    (hy : ∀ t, R x t → Realizes S y d (.pair t (.pair d ρ))) :
    Realizes S y (.app (.lam d) c) ρ := by
  obtain ⟨t,ev,ht⟩ := hx
  obtain ⟨z,ez,hz⟩ := hy t ht
  exact ⟨z,.app .lam ev ez,hz⟩

end BitXCode
