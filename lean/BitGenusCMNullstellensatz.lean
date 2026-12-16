module

public import BitGenusCMCoordinateAlgebra

@[expose] public section

/-! Evaluation of homogeneous sections at closed points and a radical membership test. -/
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


theorem zeros [IsAlgClosed K] {R : Type} [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    (J : Ideal R) (r : R)
    (h : ∀ φ : R →ₐ[K] K, (∀ a ∈ J, φ a = 0) → φ r = 0) : r ∈ J.radical := by
  let : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := K)
  rw [Ideal.radical_eq_jacobson,Ideal.jacobson]
  apply Submodule.mem_sInf.mpr
  intro M hm
  obtain ⟨le,inst⟩ := hm
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have f : Module.Finite K (R ⧸ M) := RingHom.finite_algebraMap.mp
    (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance))
  let ψ : (R ⧸ M) →ₐ[K] K := IsAlgClosed.lift
  have z := h (ψ.comp (Ideal.Quotient.mkₐ K M)) fun a ha => by
    change ψ (Ideal.Quotient.mk M a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (le ha),map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (ψ.injective (z.trans (map_zero ψ).symm))

variable (φ : (ring W) →ₐ[K] K)

def atPoint (i) := φ (variableAt W i)

theorem eval_form {F : (I → K) → K} (h : Form d F) :
    φ (lift W h) = F (atPoint φ) := by
  induction h with
  | zero n =>
    have h : (lift W (.zero n)) = 0 := by ext x; simp [lift]
    rw [h,map_zero]
  | const c =>
    have h : lift W (.const c) = algebraMap K _ c := by
      apply Subtype.ext; funext x
      change C c * X^0 = C c
      simp
    rw [h,φ.commutes]; rfl
  | @add n f g a b u v =>
    have e : lift W (a.add b) = lift W a + lift W b := by
      apply Subtype.ext; funext x; simp [lift,add_mul]
    rw [e,map_add,u,v]
  | @step n f i h u =>
    have e : lift W (.step i h) = lift W h * variableAt W i := by
      apply Subtype.ext; funext x; simp [lift,variableAt,Xc,pow_succ]; ring
    rw [e,map_mul,u];rfl
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.eval_form
