module

public import BitGenusCMTwelfth

@[expose] public section

/-! Dense open loci for computing ranks on the surface and on the divisor. -/
noncomputable section
namespace BitGenusCM.Projective
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
variable {I K G : Type} [Field K] [AddCommGroup G]

namespace Filtered
variable {W : G → I → K} {D : Model W} {q : ℕ} {s : G →+ G}

variable {U S : Set D.Carrier} {a b d e k m n t : ℕ} {J : Type} [Fintype J]
  {A B C F L : (I → K) → K}


open Model
variable {P : (I → K) → K}

theorem ambient (r : D.Regular) (v : Form d F) {z} (nz : F (W z) ≠ 0)
    (sub : ∀ y, F (D.vec y) ≠ 0 → y ∈ U) : Dense D U S := by
  intro n H h g x _
  apply Form_on_cone h
  have t : ∀ y, F (W y) * H (W y) = 0 := by
    intro y
    by_cases e : F (W y) = 0
    · rw [e,zero_mul]
    · have w := g (D.param y) (sub _ ((param_ne v).mpr e))
      exact mul_eq_zero_of_right _ (not_not.mp (mt (param_ne (D := D) h).mpr (not_not.mpr w)))
  exact (r.dom v h t).resolve_left fun e => nz (e z)

theorem deleted [IsAlgClosed K] (r : D.Regular) (f : HomRing.FiniteCoords W)
    (wide : D.Wide) (h : Form 1 F) (u : Form n A)
    (finite : {x | F (D.vec x) = 0 ∧ A (D.vec x) ≠ 0 ∧ P (D.vec x) = 0}.Finite)
    (sub : ∀ x, F (D.vec x) = 0 → A (D.vec x) ≠ 0 → P (D.vec x) ≠ 0 → x ∈ U)
    (small : ∀ x ∈ S, F (D.vec x) = 0 ∧ A (D.vec x) ≠ 0) :
    Dense D U S := by
  intro m H v t y hy
  obtain ⟨p,q⟩ := small y hy
  by_contra nz
  apply HomRing.plentiful r f wide h (u.mul v) p (mul_ne_zero q nz)
  refine finite.subset (fun x e => ?_)
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp e.2
  exact ⟨e.1,a,not_not.mp fun l => b (t x (sub x e.1 a l))⟩
end Filtered

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.Filtered.deleted
