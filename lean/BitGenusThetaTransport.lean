module

public import BitGenusThetaSixRelations

@[expose] public section

/-! Transport of two-point decompositions along a bijection of the
divisors. Relations with an opposite pair follow by cancellation. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)

theorem hit_neg {a : G} {u : T.S} (h : T.Hit a u) : T.Hit (-a) (T.flip u) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨_,T.sum_flip u v⟩

theorem free_ne {x y : T.S} (n : T.Free (T.sum (x,y))) : x ≠ y := by
  rintro rfl
  exact n.2 _ rfl

theorem free_orbit {x y : T.S} (n : T.Free (T.sum (x,y))) : ¬T.orbit x y :=
  fun h => h.elim (T.free_ne n).symm (mt (T.canonical (x,y)).mpr n.1)

variable {H : Type} [AddCommGroup H] (V : Theta H) (e : T.S ≃ V.S)
variable (flip : ∀ x, e (T.flip x) = V.flip (e x))

include flip
theorem carry_neg (a : G) : T.carry V e (-a) = - T.carry V e a := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto a
  rw [← T.sum_flip,T.carry_sum V e flip,T.carry_sum V e flip,flip,flip,V.sum_flip]

theorem carry_free {a : G} (h : T.Free a) : V.Free (T.carry V e a) := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto a
  rw [T.carry_sum V e flip]
  exact V.free_pair (e.injective.ne (T.free_ne h).symm)
    (by rw [← flip];exact e.injective.ne (mt (T.canonical (x,y)).mpr h.1))

theorem carry_hit (a : G) (x : T.S) : V.Hit (T.carry V e a) (e x) ↔ T.Hit a x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨y,rfl⟩ := e.surjective y
    exact ⟨y,(T.carry_bijective V e flip).injective ((T.carry_sum V e flip x y).trans hy)⟩
  rintro ⟨y,rfl⟩
  exact ⟨_,(T.carry_sum V e flip x y).symm⟩

theorem carry_apart {a b : G} (h : T.Apart a b) :
    V.Apart (T.carry V e a) (T.carry V e b) := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [T.carry_hit V e flip,T.carry_hit V e flip]
  exact h x

theorem carry_opposite {a b : G} (h : ¬T.Apart a (-b)) :
    T.carry V e (a+b) = T.carry V e a + T.carry V e b := by
  unfold Apart at h
  push Not at h
  obtain ⟨x,⟨y,rfl⟩,⟨z,hz⟩⟩ := h
  have qb : b = T.sum (T.flip x,T.flip z) := by rw [T.sum_flip,hz,neg_neg]
  have p : T.sum (x,y) + b = T.sum (y,T.flip z) := by
    rw [qb]
    simp only [sum,Theta.flip]
    abel
  rw [p,qb,T.carry_sum V e flip,T.carry_sum V e flip,T.carry_sum V e flip,flip,flip]
  simp only [sum,Theta.flip]
  abel

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.carry_opposite
