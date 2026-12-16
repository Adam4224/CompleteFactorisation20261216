module

public import BitGenusThetaReframe

@[expose] public section

/-! Secant formulas in a common geometric parameter. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]
open BitGenusThetaSections

variable {q : X → Option k} {j : k →+* K} {P : ProjectionData q j} {b u v : k}
namespace Reframe
variable (L : Reframe P b u v) [Infinite k]

theorem linear (a : k) {f : X → K} (m : f ∈ P.V)
    (h : ∀ z, f z = 0 ↔ L.x z = none ∨ L.x z = some a) :
    ∃ c : K, c ≠ 0 ∧ ∀ z t, L.x z = some t → f z = c * L.w z * j (t-a) := by
  have eq (z) : L.x z = some a ↔ q z = param (some b) (u*a+v) := L.e.symm_apply_eq
  obtain ⟨c,hc,g⟩ := P.linear_chord L.toFrame (u*a+v) m
    (fun z => (h z).trans (or_congr (L.pole z) (eq z)))
  refine ⟨c * j u,mul_ne_zero hc ((map_ne_zero_iff j j.injective).mpr L.unit),fun z t hz => ?_⟩
  have n : q z ≠ some b := fun e => by rw [(L.pole z).mpr e] at hz;contradiction
  rw [g z _ (L.finite hz),w,ite_eq_right n,add_sub_add_right_eq_sub,← mul_sub,map_mul]
  ring

theorem quadratic (a d : k) (ad : a ≠ d) {f : X → K} (m : f ∈ P.V)
    (h : ∀ z, f z = 0 ↔ L.x z = some a ∨ L.x z = some d) :
    ∃ c : K, c ≠ 0 ∧ ∀ z t, L.x z = some t →
      f z = c * L.w z * j ((t-a)*(t-d)) := by
  have eq (z t) : L.x z = some t ↔ q z = param (some b) (u*t+v) := L.e.symm_apply_eq
  have ne : u*a+v ≠ u*d+v := fun e => ad (mul_left_cancel₀ L.unit (add_right_cancel e))
  obtain ⟨c,hc,g⟩ := P.quadratic_chord L.toFrame _ _ ne m
    (fun z => (h z).trans (or_congr (eq z a) (eq z d)))
  refine ⟨c * j u ^ 2,mul_ne_zero hc (pow_ne_zero _ ((map_ne_zero_iff j j.injective).mpr L.unit)),
    fun z t hz => ?_⟩
  have n : q z ≠ some b := fun e => by rw [(L.pole z).mpr e] at hz;contradiction
  rw [g z _ (L.finite hz),w,ite_eq_right n,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    ← mul_sub,← mul_sub]
  simp only [map_mul]
  ring

end Reframe
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.Reframe.quadratic
