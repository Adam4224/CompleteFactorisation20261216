module

public import BitGenusCMPieces

@[expose] public section

/-! The prime ideal of a projective point, and separation by homogeneous components. -/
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


def ray (D : Model W) (x : D.Carrier) : Ideal (ring W) :=
  ⨅ a : K, ⨅ φ : ring W →ₐ[K] K, ⨅ _ : atPoint φ = a • D.vec x, RingHom.ker φ

theorem on_ray {x : D.Carrier} {r : ring W} :
    r ∈ ray D x ↔ ∀ (a : K) (φ : ring W →ₐ[K] K), atPoint φ = a • D.vec x → φ r = 0 := by
  simp only [ray,Submodule.mem_iInf,RingHom.mem_ker]

theorem lift_ray (x : D.Carrier) (h : Form d F) :
    lift W h ∈ ray D x ↔ F (D.vec x) = 0 := by
  rw [on_ray]
  constructor
  · intro u
    obtain ⟨φ,e⟩ := extend (D.vcone x)
    rw [← e,← eval_form φ h]
    exact u 1 φ (by rw [one_smul,e])
  · intro e a φ v
    rw [eval_form,v,h.scale,e,mul_zero]

variable [Infinite K]
theorem ray_test (x : D.Carrier) (r : ring W) {p : K[X]}
    (f : ∀ a (φ : ring W →ₐ[K] K), atPoint φ = a • D.vec x → φ r = eval a p) :
    r ∈ ray D x ↔ p = 0 := by
  rw [on_ray]
  constructor
  · intro h
    refine Polynomial.funext fun a => ?_
    obtain ⟨φ,e⟩ := extend ((D.vcone x).smul a)
    rw [← f a φ e,h a φ e,eval_zero]
  · rintro rfl a φ e
    rw [f a φ e,eval_zero]

instance ray_prime (x : D.Carrier) : (ray D x).IsPrime where
  ne_top' := by
    intro t
    obtain ⟨φ,e⟩ := extend (D.vcone x)
    exact one_ne_zero ((map_one φ).symm.trans
      (on_ray.mp (show (1 : ring W) ∈ ray D x by rw [t]; trivial) 1 φ (by rw [one_smul,e])))
  mem_or_mem' := by
    intro a b h
    obtain ⟨p,v,_⟩ := series a (D.vec x) (pieces a).choose_spec
    obtain ⟨q,w,_⟩ := series b (D.vec x) (pieces b).choose_spec
    rw [ray_test x a v,ray_test x b w,← mul_eq_zero]
    exact (ray_test x (a*b) (p := p*q) (fun c φ e => by rw [map_mul,v c φ e,w c φ e,eval_mul])).mp h

theorem ray_form {r : ring W} {x : D.Carrier} (h : r ∉ ray D x) :
    ∃ d F, Form d F ∧ F (D.vec x) ≠ 0 ∧ ∀ y, r ∈ ray D y → F (D.vec y) = 0 := by
  obtain ⟨n,e⟩ := pieces r
  obtain ⟨p,t,u⟩ := series r (D.vec x) e
  have nz := mt (ray_test x r t).mpr h
  obtain ⟨i,hi⟩ : ∃ i, p.coeff i ≠ 0 := by
    by_contra! f
    exact nz (by ext i; rw [f,coeff_zero])
  rw [u] at hi
  split at hi
  · rename_i lt
    refine ⟨_,_,part_form r i,hi,fun y hy => ?_⟩
    obtain ⟨q,g,v⟩ := series r (D.vec y) e
    have a := v i
    rwa [(ray_test y r g).mp hy,coeff_zero,ite_eq_left lt,eq_comm] at a
  · contradiction
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.ray_form
