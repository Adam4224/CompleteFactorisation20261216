module

public import BitGenusCMComponentStabilizer

@[expose] public section

/-! Frobenius carries curve hulls and their stabilizers to curve hulls and larger stabilizers. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace HomRing
open Filtered
variable {W : G → I → K} {D : Model W} {S T : Set D.Carrier} {F H : (I → K) → K}
  {d e n m : ℕ} {Z : Type} [Fintype Z]

variable {A : Type} [AddCommGroup A] (j : A →+ D.Carrier)


variable {s : G →+ G} {q : ℕ} (P : D.Power s q)
  (hp : ∀ i, Form q (fun X => P.F X i))

theorem test_power (h : Form d F) (y : D.Carrier) :
    F (D.vec (P.hom y)) = 0 ↔ F (P.F (D.vec y)) = 0 := by
  obtain ⟨b,hb,v⟩ := P.repr y
  change D.vec (P.hom y) = b • P.F (D.vec y) at v
  rw [v,h.scale,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hb)

include hp
theorem image_hull (S : Set D.Carrier) : P.hom '' hull D S ⊆ hull D (P.hom '' S) := by
  rintro _ ⟨y,hy,rfl⟩ d F h v
  exact (test_power P h _).mpr (hy (h.comp hp) fun x hx =>
    (test_power P h _).mp (v _ ⟨x,hx,rfl⟩))

theorem power_curve (inj : Function.Injective P.hom) (c : Curve D S) : Curve D (P.hom '' S) := by
  refine ⟨c.1.image inj.injOn,?_⟩
  rintro d F h _ ⟨x,hx,rfl⟩ nz
  have ne := mt (test_power P h x).mpr nz
  apply ((c.2 (h.comp hp) x hx ne).image P.hom).subset
  rintro _ ⟨⟨y,hy,rfl⟩,m⟩
  exact ⟨y,⟨hy,(test_power P h y).mp m⟩,rfl⟩

theorem next_component (r : D.Regular) (inj : Function.Injective P.hom)
    (f : A →+ A) (e : ∀ a, P.hom (j a) = j (f a))
    (z : D.Carrier) (stable : ∀ x ∈ S, P.hom x + z ∈ S)
    (t : components D S) :
    ∃ u : components D S, ∀ a ∈ stabilizer j t.val, f a ∈ stabilizer j u.val := by
  obtain ⟨T,h,c,b⟩ := t.property
  let V := (fun y => y+z) '' (P.hom '' T)
  have v : V ⊆ S := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact stable x (h hx)
  have p (a) (ha : a ∈ stabilizer j t.val) (y) (hy : y ∈ hull D V) :
      y + j (f a) ∈ hull D V := by
    refine hull_le (S := (fun y => y+j (f a)) '' V) ?_ (hull_shift r _ hy)
    rintro _ ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    have m : x + j a ∈ hull D T := by
      rw [b,ha,← b]
      exact subset_hull D T hx
    dsimp only
    rw [add_right_comm,← e,← map_add]
    exact hull_shift r z (image_hull P hp T ⟨_,m,rfl⟩)
  refine ⟨⟨_,V,v,(power_curve P hp inj c).shift r z,rfl⟩,fun a ha y => ⟨fun m => ?_,p a ha y⟩⟩
  have t := p _ ((stabilizer j _).neg_mem ha) _ m
  rwa [map_neg,map_neg,add_neg_cancel_right] at t
end HomRing
end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.next_component
