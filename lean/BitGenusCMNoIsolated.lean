module

public import BitGenusCMRayHeight

@[expose] public section

/-! Removing finitely many points from a hyperplane section leaves a dense subset. -/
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
theorem plentiful {x : D.Carrier} (u : Form d F) (v : Form e H)
    (h : F (D.vec x) = 0) (g : H (D.vec x) ≠ 0) :
    {y | F (D.vec y) = 0 ∧ H (D.vec y) ≠ 0}.Infinite := by
  intro t
  let s := t.toFinset.erase x
  choose A p b c using fun y : D.Carrier => Model.separate x y
  have a := v.mul (Form.product s p)
  have nz : H (D.vec x) * ∏ i ∈ s, A i (D.vec x) ≠ 0 := by simpa [b] using g
  have hle := isolate fin u a h nz (fun y hy ne => by
    by_contra eq
    have m : y ∈ s := Finset.mem_erase.mpr
      ⟨eq,t.mem_toFinset.mpr ⟨hy,left_ne_zero_of_mul ne⟩⟩
    exact right_ne_zero_of_mul ne (Finset.prod_eq_zero m (c y (Ne.symm eq))))
  exact (by norm_num : ¬ (2 : ENat) ≤ 1) ((height r fin big x).trans hle)
end HomRing

end BitGenusCM.Projective
set_option linter.hashCommand false in
#print axioms BitGenusCM.Projective.HomRing.plentiful
