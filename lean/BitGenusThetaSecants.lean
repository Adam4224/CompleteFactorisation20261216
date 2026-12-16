module

public import BitGenusTheta

@[expose] public section

/-! Secants of the theta divisor. The restriction of a paired section
cuts out two involution orbits, also when the two orbits coincide. -/
noncomputable section
namespace BitGenusTheta.Theta
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {G : Type} [AddCommGroup G] (T : Theta G)

def orbit (a z : T.S) := z = a ∨ z = T.flip a

theorem orbit_symm {a z : T.S} (h : T.orbit a z) : T.orbit z a := by
  rcases h with rfl|rfl
  · exact .inl rfl
  · exact .inr (T.flip_flip _).symm

theorem orbit_trans {a b z : T.S} (h : T.orbit a b) (k : T.orbit b z) : T.orbit a z := by
  rcases h with rfl|rfl
  · exact k
  rcases k with rfl|rfl
  · exact .inr rfl
  · exact .inl (T.flip_flip _)

theorem outside (a b : T.S) : ∃ z : T.S, ¬ T.orbit a z ∧ ¬ T.orbit b z := by
  obtain ⟨z,hz,h⟩ := T.infinite.exists_notMem_finite
    (show ({a.val,(T.flip a).val,b.val,(T.flip b).val} : Set G).Finite by simp)
  refine ⟨⟨z,hz⟩,?_⟩
  simpa only [orbit,Subtype.ext_iff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or,and_assoc]
    using h

theorem minus_secant (a b z : T.S) (h : b ≠ T.flip a) :
    z.val - T.sum (a,b) ∈ T.S ↔ z = a ∨ z = b := by
  have ne := mt (T.canonical (a,b)).mp h
  constructor
  · intro hz
    have hy := ((T.incidence _ _).mp ⟨z.property,hz⟩).2
    let y : T.S := ⟨_,hy⟩
    have eq : T.sum (z,y) = T.sum (a,b) := by
      change z.val + (T.c + T.sum (a,b) - z.val) - T.c = _
      abel
    exact (T.unique (a,b) (z,y) ne eq).imp (congrArg Prod.fst) (congrArg Prod.fst)
  · rintro (e|e) <;> subst z
    · rw [show a.val - T.sum (a,b) = T.c - b.val by simp only [sum]; abel,T.symmetry]
      exact b.property
    · rw [show b.val - T.sum (a,b) = T.c - a.val by simp only [sum]; abel,T.symmetry]
      exact a.property

theorem secant (a b z : T.S) (h : b ≠ T.flip a) :
    (z.val + T.sum (a,b) ∈ T.S ∨ z.val - T.sum (a,b) ∈ T.S) ↔
    T.orbit a z ∨ T.orbit b z := by
  have e : z.val + T.sum (a,b) ∈ T.S ↔ (T.flip z).val - T.sum (a,b) ∈ T.S := by
    change _ ↔ T.c - z.val - _ ∈ T.S
    rw [sub_sub,T.symmetry]
  rw [e,T.minus_secant a b _ h,T.minus_secant a b _ h,
    show T.flip z = a ↔ z = T.flip a from ⟨fun e => by rw [← e,T.flip_flip],fun e => by rw [e,T.flip_flip]⟩,
    show T.flip z = b ↔ z = T.flip b from ⟨fun e => by rw [← e,T.flip_flip],fun e => by rw [e,T.flip_flip]⟩]
  unfold orbit
  tauto

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.secant
