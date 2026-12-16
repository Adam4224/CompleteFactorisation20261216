module

public import BitGenusCMMinimalCurves

@[expose] public section

/-! An infinite irreducible locus through a point gives a strict chain of prime ideals. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K]

variable {W : G → I → K} {d e : ℕ} {f g : G → K}

open Polynomial
namespace HomRing

variable [AddCommGroup G] {D : Model W} {F H : (I → K) → K}

variable {S T : Set D.Carrier}


theorem Curve.prime [Infinite K] (c : Curve D S) : (vanish D S).IsPrime := by
  have r (a : ring W) (h : a ∉ vanish D S) : {x ∈ S | a ∈ ray D x}.Finite := by
    rw [mem_vanish] at h
    push Not at h
    obtain ⟨x,hx,t⟩ := h
    obtain ⟨d,F,f,v,u⟩ := ray_form t
    exact (c.2 f x hx v).subset (fun y e => ⟨e.1,u y e.2⟩)
  obtain ⟨x,hx⟩ := c.1.nonempty
  refine ⟨fun h => (ray_prime x).ne_top (top_le_iff.mp fun a _ =>
    mem_vanish.mp (show a ∈ vanish D S by rw [h];trivial) x hx),?_⟩
  intro a b h
  by_contra! t
  apply c.1
  refine ((r a t.1).union (r b t.2)).subset (fun y hy => ?_)
  exact ((ray_prime y).mem_or_mem (mem_vanish.mp h y hy)).imp (fun e => ⟨hy,e⟩) (fun e => ⟨hy,e⟩)

theorem Curve.below (c : Curve D S) {x : D.Carrier} (hx : x ∈ S) : vanish D S < ray D x := by
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra! t
    exact c.1 ((Set.finite_singleton x).subset fun y hy => t y hy)
  obtain ⟨F,h,u,v⟩ := Model.separate y x
  refine lt_of_le_not_ge (fun _ h => mem_vanish.mp h _ hx) (fun l => ?_)
  have e := mem_vanish.mp (l ((lift_ray x h).mpr (v ne))) y hy
  exact one_ne_zero (u.symm.trans ((lift_ray y h).mp e))

theorem nonzero {x : D.Carrier} (h : Form d F) (u : F (D.vec x) ≠ 0)
    (v : ∀ y ∈ S, F (D.vec y) = 0) : ⊥ < vanish D S := by
  refine lt_of_le_not_ge bot_le (fun l => ?_)
  have z := l (show lift W h ∈ vanish D S from mem_vanish.mpr fun y t => (lift_ray y h).mpr (v y t))
  exact u ((lift_ray x h).mp ((bot_le : (⊥ : Ideal (ring W)) ≤ ray D x) z))

theorem shift_nonzero (r : D.Regular) {x : D.Carrier} (h : Form d F) (u : F (D.vec x) ≠ 0)
    (v : ∀ y ∈ S, F (D.vec y) = 0) (z : D.Carrier) :
    ⊥ < vanish D ((fun y => y+z) '' S) := by
  obtain ⟨j,a,_,e⟩ := D.sum_vec (x+z) (-z)
  rw [add_neg_cancel_right] at e
  have t := h.comp (P := fun X => D.col j X (D.vec (-z))) (fun i =>
    r.column (A := id) (B := fun _ => D.vec (-z)) (fun k => Form.coord k) (fun _ => Form.const _) i j)
  apply nonzero (x := x+z) t
  · rw [e,h.scale] at u
    exact right_ne_zero_of_mul u
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨b,f⟩ := D.col_vec (y+z) (-z) j
    rw [f,add_neg_cancel_right,h.scale,v y hy,mul_zero]
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.shift_nonzero
