module

public import BitGenusCMConePoints

@[expose] public section

/-! If two hyperplanes miss each other, their ideal absorbs all sufficiently high degrees. -/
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


def vertex (W : G → I → K) := Ideal.span (Set.range (variableAt W))

omit [AddCommGroup G] in
theorem lift_mem (W : G → I → K) (h : Form d F) : lift W h ∈ vertex W ^ d := by
  induction h with
  | zero n =>
    rw [show (lift W (.zero n)) = 0 by ext x; simp [lift]]
    exact Ideal.zero_mem _
  | const c => rw [pow_zero,Ideal.one_eq_top]; trivial
  | @add n f g a b u v =>
    have e : lift W (a.add b) = lift W a + lift W b := by
      apply Subtype.ext; funext x; simp [lift,add_mul]
    rw [e]
    exact Ideal.add_mem _ u v
  | @step n f i h u =>
    have e : lift W (.step i h) = lift W h * variableAt W i := by
      apply Subtype.ext; funext x; simp [lift,variableAt,Xc,pow_succ]; ring
    rw [e,pow_succ]
    exact Ideal.mul_mem_mul u (Ideal.subset_span ⟨i,rfl⟩)

variable [IsAlgClosed K]
theorem high (finiteW : FiniteCoords W) (u : Form 1 F) (v : Form 1 H)
    (miss : ∀ x : D.Carrier, F (D.vec x) = 0 → H (D.vec x) ≠ 0) :
    ∃ n, ∀ m, n ≤ m → ∀ P (p : Form m P), lift W p ∈ Ideal.span {lift W u,lift W v} := by
  let := finite finiteW
  let := Algebra.FiniteType.isNoetherianRing K (ring W)
  let J := Ideal.span {lift W u,lift W v}
  have sub : vertex W ≤ J.radical := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply zeros (K := K)
    intro φ h
    have e := (eval_form φ u).symm.trans (h _ (Ideal.subset_span (Set.mem_insert _ _)))
    have f := (eval_form φ v).symm.trans (h _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    by_contra ne
    have nz : atPoint φ ≠ 0 := fun g => ne (congrFun g i)
    let x : D.Carrier := point (cone φ) nz
    obtain ⟨a,_,r⟩ := norm_spec (atPoint φ)
    change D.vec x = _ at r
    exact miss x (by rw [r,u.scale,e,mul_zero]) (by rw [r,v.scale,f,mul_zero])
  obtain ⟨n,e⟩ := Ideal.exists_pow_le_of_le_radical_of_fg sub (IsNoetherian.noetherian _)
  exact ⟨n,fun _ le _ p => e (Ideal.pow_le_pow_right le (lift_mem W p))⟩
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.high
