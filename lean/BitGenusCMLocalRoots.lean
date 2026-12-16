module

public import BitGenusCMAvoidShifts

@[expose] public section

/-! Constructing a local fourth root of the theta hyperplane at any finite family of parameter points. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Model
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {F H L : (I → K) → K} {d : ℕ} {Z : Type} [Fintype Z]


structure FourthRoot (W : G → I → K) (F : (I → K) → K) (x : Z → G) where
  A : (I → K) → K
  B : (I → K) → K
  C : (I → K) → K
  ha : Form 4 A
  hb : Form 1 B
  hc : Form 1 C
  eq : ∀ y, A (W y) * F (W y) = B (W y)^4 * C (W y)
  unit : ∀ i, A (W (x i)) ≠ 0 ∧ C (W (x i)) ≠ 0

omit [AddCommGroup G] in
theorem transfer {A B : (I → K) → K} (a : Form d A) (b : Form d B)
    (e : ∀ y, A (W y) = B (W y)) {X : I → K} (h : Cone W X) : A X = B X :=
  h _ _ a.poly b.poly fun c y => by rw [a.scale,b.scale,e]

theorem fourth [Infinite K] (r : D.Regular) (h : Form 1 F)
    {y} (hy : F (W y) ≠ 0) (x : Z → G)
    (twice : ∀ z : G, ∃ a, -(a+a) = z)
    (quartet : ∀ a : G, ∃ B, Form 1 B ∧ ∀ z,
      B (W z)^4 = F (W z) * F (W (z+a))^2 * F (W (z-(a+a)))) :
    Nonempty (FourthRoot W F x) := by
  obtain ⟨a,u⟩ := generic r h hy x twice
  obtain ⟨B,p,e⟩ := quartet a
  obtain ⟨C,q,t⟩ := D.avoid_many x
  obtain ⟨A,w,b⟩ := r.balanced a 0 a h h q h
  simp only [add_zero,sub_zero,sub_add_cancel,show ∀ z : G, z-a-a = z-(a+a) from fun z => by abel] at b
  refine ⟨⟨A,B,C,w,p,q,fun z => ?_,fun i => ?_⟩⟩
  · rw [e,← b];ring
  · have v := u i
    rw [← b]
    exact ⟨mul_ne_zero (mul_ne_zero v.1 v.1) (mul_ne_zero (t i) v.2),t i⟩
end Model

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Model.fourth
