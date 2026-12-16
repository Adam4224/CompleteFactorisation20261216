module

public import BitGenusThetaTransport
public import BitGenusThetaSeparateFour

@[expose] public section

/-! Residual pair for a fibre and four points. -/
noncomputable section
namespace BitGenusTheta.Theta
open BitGenusPeriodic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {G : Type} [AddCommGroup G] (T : Theta G)
variable {K : Type} [Field K]

def Miss (a : G) (z : T.S) := ¬ T.Hit a z ∧ ¬ T.Hit a (T.flip z)

theorem hits_finite {a : G} (n : a ≠ 0) : {u | T.Hit a u}.Finite := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto a
  exact (show ({x,y} : Set T.S).Finite by simp).subset fun _ h => T.hit_cases n h

theorem miss_finite {a : G} (n : a ≠ 0) : {z | ¬T.Miss a z}.Finite := by
  have h := T.hits_finite n
  apply (h.union (h.image T.flip)).subset
  intro z hz
  by_cases m : T.Hit a z
  · exact .inl m
  exact .inr ⟨T.flip z,Classical.byContradiction (fun e => hz ⟨m,e⟩),T.flip_flip _⟩

theorem hit_axis {a : G} (n : a ≠ 0) (z : T.S) :
    z.val ∈ T.axis a ↔ T.Hit a z := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto a
  refine (T.minus_secant x y z (mt (T.canonical (x,y)).mpr n)).trans ⟨?_,T.hit_cases n⟩
  rintro (rfl|rfl)
  · exact T.hit_left ..
  exact T.hit_right ..

theorem hit_subset {a b : G} (na : T.Free a) (nb : b ≠ 0)
    (sub : ∀ u, T.Hit a u → T.Hit b u) : a = b := by
  obtain ⟨⟨x,y⟩,rfl⟩ := T.onto a
  obtain ⟨v,rfl⟩ := sub x (T.hit_left x y)
  rcases T.hit_cases nb (sub y (T.hit_right x y)) with e|e
  · exact (T.free_ne na e.symm).elim
  rw [e]

def Base (a b : G) (z u : T.S) := T.Hit a u ∨ T.Hit b u ∨ T.orbit z u

theorem residual {a b : G} (na : a ≠ 0) (nb : b ≠ 0) (nc : -(a+b) ≠ 0)
    {z : T.S} (m : T.Miss (-(a+b)) z) (W : Submodule K (G → K)) (q : T.Quartets W) :
    ∃ f ∈ W, ∀ u : T.S, f u.val = 0 ↔ T.Base a b z u ∨ T.Hit (-(a+b)) u := by
  obtain ⟨⟨x,y⟩,e⟩ := T.onto (-(a+b))
  have balance : a+b+T.sum (x,z)+T.sum (y,T.flip z) = 0 := by
    rw [add_assoc _ (T.sum (x,z)),show T.sum (x,z)+T.sum (y,T.flip z) = T.sum (x,y) by
      simp only [sum,flip];abel,e,add_neg_cancel]
  obtain ⟨f,hf,h⟩ := q _ _ _ _ balance
  rw [← e] at m nc
  have nx : z ≠ T.flip x := fun ez => m.2 (by rw [ez,T.flip_flip];exact T.hit_left ..)
  have ny : T.flip z ≠ T.flip y := fun ez => m.1
    (by rw [T.flip_flip.injective ez];exact T.hit_right ..)
  have ex (u : T.S) : u.val ∈ T.axis (T.sum (x,z)) ↔ u = x ∨ u = z := T.minus_secant x z u nx
  have ey (u : T.S) : u.val ∈ T.axis (T.sum (y,T.flip z)) ↔ u = y ∨ u = T.flip z :=
    T.minus_secant y _ u ny
  refine ⟨f,hf,fun u => ?_⟩
  rw [h,T.hit_axis na,T.hit_axis nb,ex,ey,← e,← T.hit_axis nc]
  have r : u.val ∈ T.axis (T.sum (x,y)) ↔ u = x ∨ u = y :=
    T.minus_secant _ _ _ (mt (T.canonical (x,y)).mpr nc)
  rw [r]
  simp only [Base,orbit,or_assoc,or_left_comm,or_comm]

end BitGenusTheta.Theta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Theta.residual
