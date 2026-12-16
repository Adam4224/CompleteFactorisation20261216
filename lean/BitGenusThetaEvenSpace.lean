module

public import BitGenusThetaSeparateFour

@[expose] public section

/-! Two independent differences between sheets give the sharp bound
of five on the space of even quartic sections. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {X K : Type} [Field K]

def invariantSpace (W : Submodule K (X → K)) (i : X → X) (r : X → K) : Submodule K (X → K) where
  carrier := {f | f ∈ W ∧ ∀ x, f (i x) = r x * f x}
  zero_mem' := ⟨W.zero_mem,fun _ => (mul_zero _).symm⟩
  add_mem' := fun {x y} hx hy => ⟨W.add_mem hx.1 hy.1,fun a => by
    rw [Pi.add_apply,hx.2,hy.2,Pi.add_apply,mul_add]⟩
  smul_mem' := fun c _ h => ⟨W.smul_mem c h.1,fun a => by
    rw [Pi.smul_apply,h.2,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]⟩

theorem invariant_dim (W : Submodule K (X → K)) [Module.Finite K W] (i : X → X) (r : X → K)
    (dim : finrank K W ≤ 7) (x y : X)
    (h : ∃ f ∈ W, f x ≠ 0 ∧ f (i x) = 0 ∧ f y = 0 ∧ f (i y) = 0)
    (g : ∃ f ∈ W, f y ≠ 0 ∧ f (i y) = 0 ∧ f x = 0 ∧ f (i x) = 0)
    (nz : ∀ z, r z ≠ 0) :
    Module.Finite K (invariantSpace W i r) ∧ finrank K (invariantSpace W i r) ≤ 5 := by
  let D : W →ₗ[K] K := (LinearMap.proj (i x)).comp W.subtype -
    r x • (LinearMap.proj x).comp W.subtype
  let A := D.ker.map W.subtype
  obtain ⟨s,hs,hx,hi,_,_⟩ := h
  obtain ⟨t,ht,hy,hj,tx,ti⟩ := g
  have a : A < W := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro f ⟨u,_,rfl⟩; exact u.property
    · intro sub
      obtain ⟨u,hu,eq⟩ := sub hs
      have v : u.val (i x) - r x * u.val x = 0 := hu
      change u.val = s at eq
      rw [eq,hi,zero_sub,neg_eq_zero] at v
      exact mul_ne_zero (nz x) hx v
  let : Module.Finite K A := Submodule.finiteDimensional_of_le a.le
  have b : invariantSpace W i r < A := by
    refine lt_of_le_not_ge ?_ ?_
    · intro f hf
      exact ⟨⟨f,hf.1⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf.2 x)),rfl⟩
    · intro sub
      have tA : t ∈ A := ⟨⟨t,ht⟩,LinearMap.mem_ker.mpr (sub_eq_zero.mpr
        (show t (i x) = r x * t x by rw [ti,tx,mul_zero])),rfl⟩
      exact mul_ne_zero (nz y) hy (((sub tA).2 y).symm.trans hj)
  have h1 := Submodule.finrank_lt_finrank_of_lt a
  have h2 := Submodule.finrank_lt_finrank_of_lt b
  exact ⟨Submodule.finiteDimensional_of_le b.le,by omega⟩

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.invariant_dim
