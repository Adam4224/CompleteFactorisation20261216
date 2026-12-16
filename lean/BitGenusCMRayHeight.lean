module

public import BitGenusCMCurvePrime

@[expose] public section

/-! A point ideal on the cone has height at least two. -/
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

variable [IsAlgClosed K] (r : D.Regular) (fin : FiniteCoords W) (big : D.Wide)


include r fin big in
theorem height (x : D.Carrier) : 2 ≤ (ray D x).height := by
  have inf := Model.Wide.infinite (D := D) big (Form.zero 1)
  obtain ⟨y,ne⟩ : ∃ y : D.Carrier, y ≠ x := by
    by_contra! h
    apply inf
    exact (Set.finite_singleton x).subset (fun z _ => h z)
  obtain ⟨F,u,v,w⟩ := Model.separate y x
  obtain ⟨S,t,c⟩ := select fin (Model.Wide.infinite (D := D) big u)
  obtain ⟨z,hz⟩ := c.1.nonempty
  let T := (fun y => y+(x-z)) '' S
  have l : ⊥ < vanish D T := shift_nonzero r (x := y) u (by rw [v]; exact one_ne_zero)
    (fun k hk => t hk) _
  have g : Curve D T := c.shift r _
  have e := g.below (show x ∈ T from ⟨z,hz,by abel⟩)
  let := g.prime
  let := domain r.dom
  have a := Ideal.height_add_one_le_of_lt_of_isPrime l
  have b := Ideal.height_add_one_le_of_lt_of_isPrime e
  exact (show 2 = (0 : ENat)+1+1 by norm_num).le.trans
    ((add_le_add_left ((add_le_add_left bot_le 1).trans a) 1).trans b)

include fin in
theorem isolate {x : D.Carrier} (u : Form d F) (v : Form e H)
    (h : F (D.vec x) = 0) (g : H (D.vec x) ≠ 0)
    (single : ∀ y, F (D.vec y) = 0 → H (D.vec y) ≠ 0 → y = x) :
    (ray D x).height ≤ 1 := by
  let := finite fin
  let := Algebra.FiniteType.isNoetherianRing K (ring W)
  let J := Ideal.span ({lift W u} : Set (ring W))
  refine Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J _
    ⟨⟨ray_prime _,(Ideal.span_singleton_le_iff_mem _).mpr ((lift_ray x u).mpr h)⟩,?_⟩
  rintro Q ⟨pq,le⟩ sub a ha
  have t : a * lift W v ∈ Q := by
    rw [← pq.radical]
    refine zeros (K := K) Q _ (fun φ z => ?_)
    rw [map_mul]
    by_cases nz : atPoint φ = 0
    · exact mul_eq_zero_of_left (on_ray.mp ha 0 φ (by rw [zero_smul,nz])) _
    let y : D.Carrier := point (cone φ) nz
    obtain ⟨c,hc,b⟩ := norm_spec (atPoint φ)
    change D.vec y = _ at b
    have q := (eval_form φ u).symm.trans (z _ ((Ideal.span_singleton_le_iff_mem _).mp le))
    by_cases hv : φ (lift W v) = 0
    · exact mul_eq_zero_of_right _ hv
    have t : y = x := single y (by rw [b,u.scale,q,mul_zero]) (by
      rw [b,v.scale,← eval_form φ v];exact mul_ne_zero (pow_ne_zero _ hc) hv)
    refine mul_eq_zero_of_left (on_ray.mp ha c⁻¹ φ ?_) _
    rw [← t,b,inv_smul_smul₀ hc]
  exact (pq.mem_or_mem t).resolve_right (fun l => g ((lift_ray x v).mp (sub l)))
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.isolate
