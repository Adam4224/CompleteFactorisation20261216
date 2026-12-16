module

public import BitXData

@[expose] public section

/-! Transport changes the type of the certificate. A change of an index,
witnessed by equality, preserves the representation of the value. -/
namespace BitXCode
universe u v
variable {α β : Sort u}

theorem rel_congr {I : Sort v} (A : I → Sort u) (R : ∀ i, Rel (A i))
    {i j : I} (h : i = j) : HEq (R i) (R j) := by
  cases h
  rfl

theorem cast_rule (R : Rel α) (S : Rel β) (eq : α = β) (r : HEq R S) (ρ : T) :
    Realizes (Arrow R (fun _ => S)) (cast eq) (.lam .arg) ρ := by
  cases eq
  obtain rfl := eq_of_heq r
  apply Realizes.lam
  exact fun _ _ h => ⟨_,.arg,h⟩

theorem mpr_rule (R : Rel α) (S : Rel β) (eq : α = β) (r : HEq R S) (ρ : T) :
    Realizes (Arrow S (fun _ => R)) (Eq.mpr eq) (.lam .arg) ρ := by
  cases eq
  obtain rfl := eq_of_heq r
  apply Realizes.lam
  exact fun _ _ h => ⟨_,.arg,h⟩

end BitXCode
