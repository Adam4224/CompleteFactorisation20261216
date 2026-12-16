module

public import BitGenusCMRays

@[expose] public section

/-! Infinite minimal loci are irreducible and remain so under the group law. -/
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


def vanish (D : Model W) (S : Set D.Carrier) : Ideal (ring W) := ⨅ x ∈ S, ray D x

theorem mem_vanish {r : ring W} : r ∈ vanish D S ↔ ∀ x ∈ S, r ∈ ray D x := by
  simp only [vanish,Submodule.mem_iInf]

def Curve (D : Model W) (S : Set D.Carrier) : Prop :=
  S.Infinite ∧ ∀ ⦃d⦄ ⦃F : (I → K) → K⦄, Form d F → ∀ x ∈ S, F (D.vec x) ≠ 0 →
    {y ∈ S | F (D.vec y) = 0}.Finite

theorem select (fin : FiniteCoords W) (e : S.Infinite) : ∃ T ⊆ S, Curve D T := by
  let := finite fin
  let := Algebra.FiniteType.isNoetherianRing K (ring W)
  let C := {J : Ideal (ring W) | ∃ T ⊆ S, T.Infinite ∧ J = vanish D T}
  obtain ⟨J,⟨T,t,p,rfl⟩,m⟩ := (wellFounded_gt (α := Ideal (ring W))).has_min C
    ⟨_,S,Set.Subset.rfl,e,rfl⟩
  refine ⟨T,t,p,fun d F h x hx ne => ?_⟩
  by_contra inf
  let U := {y ∈ T | F (D.vec y) = 0}
  apply m (vanish D U) ⟨U,fun _ h => t h.1,inf,rfl⟩
  refine lt_of_le_not_ge (fun a ha => mem_vanish.mpr fun y hy => mem_vanish.mp ha y hy.1) ?_
  intro l
  have u : lift W h ∈ vanish D U := mem_vanish.mpr fun y hy => (lift_ray y h).mpr hy.2
  exact ne ((lift_ray x h).mp (mem_vanish.mp (l u) x hx))

theorem Curve.shift (c : Curve D S) (r : D.Regular) (z : D.Carrier) :
    Curve D ((fun y => y+z) '' S) := by
  refine ⟨c.1.image (show Function.Injective (fun x => x+z) from fun _ _ t => add_right_cancel t).injOn,?_⟩
  rintro n P p _ ⟨x,hx,rfl⟩ nz
  obtain ⟨j,a,_,e⟩ := D.sum_vec x z
  let A := fun X => D.col j X (D.vec z)
  have u := p.comp (P := A) (fun i => r.column (A := id) (B := fun _ => D.vec z)
    (fun k => Form.coord k) (fun _ => Form.const _) i j)
  have h : P (A (D.vec x)) ≠ 0 := by
    rw [e,p.scale] at nz
    exact right_ne_zero_of_mul nz
  apply ((c.2 u x hx h).image (fun y => y+z)).subset
  rintro _ ⟨⟨y,hy,rfl⟩,t⟩
  refine ⟨y,⟨hy,?_⟩,rfl⟩
  obtain ⟨b,f⟩ := D.col_vec y z j
  change P (D.col j (D.vec y) (D.vec z)) = 0
  rw [f,p.scale,t,mul_zero]
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.Curve.shift
