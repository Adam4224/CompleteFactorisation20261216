module

public import BitGenusCMCoefficients
public import BitGenusCMNullstellensatz

@[expose] public section

/-! Closed points of the graded algebra correspond to the vectors in the affine cone. -/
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


theorem witness {F : (I → K) → K} (W : G → I → K) (h : Poly F) :
    ∃ r : ring W, (∀ a x, eval a (r.val x) = F (a • W x)) ∧
      ∀ φ : (ring W) →ₐ[K] K, φ r = F (atPoint φ) := by
  induction h with
  | const c =>
    refine ⟨algebraMap K _ c,fun a x => eval_C,fun φ => φ.commutes c⟩
  | coord i =>
    refine ⟨variableAt W i,fun a x => ?_,fun φ => rfl⟩
    change eval a (C (W x i) * X) = a * W x i
    rw [eval_mul,eval_C,eval_X,mul_comm]
  | add _ _ u v =>
    obtain ⟨a,e,p⟩ := u
    obtain ⟨b,t,q⟩ := v
    exact ⟨a+b,fun r x => (eval_add.trans (congrArg₂ (· + ·) (e r x) (t r x))),
      fun φ => by rw [map_add,p,q]⟩
  | mul _ _ u v =>
    obtain ⟨a,e,p⟩ := u
    obtain ⟨b,t,q⟩ := v
    exact ⟨a*b,fun r x => (eval_mul.trans (congrArg₂ (· * ·) (e r x) (t r x))),
      fun φ => by rw [map_mul,p,q]⟩

theorem cone [Infinite K] (φ : (ring W) →ₐ[K] K) : Cone W (atPoint φ) := by
  intro F H h u e
  obtain ⟨a,p,v⟩ := witness W h
  obtain ⟨b,q,t⟩ := witness W u
  have r : a = b := by
    apply Subtype.ext
    funext x
    exact Polynomial.funext fun z => by rw [p,q,e]
  rw [← v,← t,r]

theorem extend {X : I → K} (h : Cone W X) :
    ∃ φ : (ring W) →ₐ[K] K, atPoint φ = X := by
  have u (a : ring W) : ∃ F, Poly F ∧ ∀ r x, eval r (a.val x) = F (r • W x) := by
    obtain ⟨a,ha⟩ := a
    change ∃ F, Poly F ∧ ∀ r x, eval r (a x) = F (r • W x)
    induction ha using Algebra.adjoin_induction with
    | mem f t =>
      obtain ⟨i,rfl⟩ := t
      exact ⟨_,.coord i,fun r x => by simp only [Xc,eval_mul,eval_C,eval_X,Pi.smul_apply,smul_eq_mul]; exact mul_comm _ _⟩
    | algebraMap a => exact ⟨_,.const a,fun r x => eval_C⟩
    | add _ _ _ _ u v =>
      obtain ⟨F,a,e⟩ := u
      obtain ⟨H,b,t⟩ := v
      exact ⟨_,a.add b,fun r x => by simp only [Pi.add_apply,eval_add,e,t]⟩
    | mul _ _ _ _ u v =>
      obtain ⟨F,a,e⟩ := u
      obtain ⟨H,b,t⟩ := v
      exact ⟨_,a.mul b,fun r x => by simp only [Pi.mul_apply,eval_mul,e,t]⟩
  choose F p e using u
  let φ : (ring W) →ₐ[K] K := {
    toFun a := F a X
    map_add' a b := h _ _ (p _) ((p a).add (p b)) fun r x => by
      simp only [← e,Subalgebra.coe_add,Pi.add_apply,eval_add]
    map_mul' a b := h _ _ (p _) ((p a).mul (p b)) fun r x => by
      simp only [← e,Subalgebra.coe_mul,Pi.mul_apply,eval_mul]
    map_one' := h _ _ (p _) (.const 1) fun r x => by rw [← e]; exact eval_one
    map_zero' := h _ _ (p _) (.const 0) fun r x => by rw [← e]; exact eval_zero
    commutes' c := h _ _ (p _) (.const c) fun r x => by rw [← e]; exact eval_C }
  exact ⟨φ,funext fun i => h _ _ (p (variableAt W i)) (.coord i) fun r x => by
    rw [← e];simp only [variableAt,Xc,eval_mul,eval_C,eval_X,Pi.smul_apply,smul_eq_mul]; exact mul_comm _ _⟩
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.extend
