module

public import BitGenusThetaDisplay

@[expose] public section

/-! Independently prescribe the two odd values. Together with the
even quartics these span the full space. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

namespace Display
variable {j : k →+* K} {P : k → K} (D : Display X j P)

theorem rank_split {U : Submodule K (X → K)} [Module.Finite K U] (h : D.HasQuads U) :
    5 + finrank K (minus U D.i) ≤ finrank K U := by
  have pl : plus U D.i ≤ U := fun _ h => h.1
  have ml : minus U D.i ≤ U := fun _ h => h.1
  let := Submodule.finiteDimensional_of_le pl
  let := Submodule.finiteDimensional_of_le ml
  have zero : plus U D.i ⊓ minus U D.i = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    funext x
    have e : f x = -f x := (hf.1.2 x).symm.trans (hf.2.2 x)
    exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp e))).resolve_left D.two
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (plus U D.i) (minus U D.i)
  rw [zero,finrank_bot,add_zero] at eq
  have h5 : D.HasQuads (plus U D.i) :=
    fun a b c d ab cd => ⟨h a b c d ab cd,fun z => by simp only [D.same]⟩
  exact (Nat.add_le_add_right (D.five h5) _).trans
    (eq.ge.trans (Submodule.finrank_mono (sup_le pl ml)))

theorem minus_onto {U : Submodule K (X → K)} {x y : X} {f g : X → K}
    (mf : f ∈ minus U D.i) (mg : g ∈ minus U D.i)
    (fx : f x = 0) (fy : f y ≠ 0) (gx : g x ≠ 0) (gy : g y = 0) :
    Function.Surjective (tests (minus U D.i) ![x,y]) := by
  apply tests_onto
  intro i
  fin_cases i
  · refine ⟨g,mg,gx,fun j h => ?_⟩
    fin_cases j
    · contradiction
    exact gy
  · refine ⟨f,mf,fy,fun j h => ?_⟩
    fin_cases j
    · exact fx
    contradiction

theorem odd_zero {x y : X} {f g : X → K}
    (mf : f ∈ minus D.W D.i) (mg : g ∈ minus D.W D.i)
    (fx : f x = 0) (fy : f y ≠ 0) (gx : g x ≠ 0) (gy : g y = 0)
    {h : X → K} (m : h ∈ minus D.W D.i) (hx : h x = 0) (hy : h y = 0) : h = 0 := by
  let := D.small.1
  let := Submodule.finiteDimensional_of_le (show minus D.W D.i ≤ D.W from fun _ h => h.1)
  have b := (D.rank_split D.quad).trans D.small.2
  refine tests_zero _ (show finrank K (minus D.W D.i) ≤ 2 by omega)
    _ (D.minus_onto mf mg fx fy gx gy) m ?_
  intro i
  fin_cases i
  · exact hx
  exact hy

theorem span {U : Submodule K (X → K)} (le : U ≤ D.W) (h : D.HasQuads U)
    {x y : X} {f g : X → K}
    (mf : f ∈ minus U D.i) (mg : g ∈ minus U D.i)
    (fx : f x = 0) (fy : f y ≠ 0) (gx : g x ≠ 0) (gy : g y = 0) : U = D.W := by
  let := D.small.1
  let := Submodule.finiteDimensional_of_le le
  let := Submodule.finiteDimensional_of_le (show minus U D.i ≤ U from fun _ h => h.1)
  have l := LinearMap.finrank_le_finrank_of_surjective (D.minus_onto mf mg fx fy gx gy)
  rw [finrank_fin_fun] at l
  exact Submodule.eq_of_le_of_finrank_le le (D.small.2.trans
    ((Nat.add_le_add_left l 5).trans (D.rank_split h)))

end Display
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Display.span
