module

public import BitGenusThetaFrame

@[expose] public section

/-! Factoring the secants in the chart centred at the marked point. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]

namespace ProjectionData
variable {q : X → Option k} {j : k →+* K} (P : ProjectionData q j)

open BitGenusThetaSections
variable [Infinite k] {b : k} (L : P.Frame b)

theorem linear_chord (a : k) {f : X → K} (m : f ∈ P.V)
    (h : ∀ x, f x = 0 ↔ q x = some b ∨ q x = param (some b) a) :
    ∃ c : K, c ≠ 0 ∧ ∀ x t, q x = param (some b) t → f x = c * L.l x * j (t-a) := by
  let g := P.lin b - j a • L.l
  have gm : g ∈ P.V := P.V.sub_mem (P.lin_mem _) (P.V.smul_mem _ L.mem)
  have val (x : X) (t : k) (hx : q x = param (some b) t) : g x = L.l x * j (t-a) := by
    dsimp only [g]
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,(L.scale x t hx).2.1,map_sub]
    ring
  have gh (x : X) : g x = 0 ↔ q x = some b ∨ q x = param (some b) a := by
    by_cases hx : q x = some b
    · simp [hx,g,L.top _ hx,P.lin_finite _ hx]
    obtain ⟨t,e⟩ := fills hx
    rw [val _ _ e.symm,or_iff_right hx,← e,(param_inj _).eq_iff,mul_eq_zero,
      or_iff_right (L.scale _ _ e.symm).1,map_eq_zero_iff j j.injective,sub_eq_zero]
  obtain ⟨c,hc,eq⟩ := P.proportional (Ne.symm (avoids _ _)) m gm h gh
  exact ⟨c,hc,fun x t hx => by rw [eq,val _ _ hx,mul_assoc]⟩

theorem quadratic_chord (a d : k) (ne : a ≠ d) {f : X → K} (m : f ∈ P.V)
    (h : ∀ x, f x = 0 ↔ q x = param (some b) a ∨ q x = param (some b) d) :
    ∃ c : K, c ≠ 0 ∧ ∀ x t, q x = param (some b) t →
      f x = c * L.l x * j ((t-a)*(t-d)) := by
  let g := P.d - j (a+d) • P.lin b + j (a*d) • L.l
  have gm : g ∈ P.V :=
    P.V.add_mem (P.V.sub_mem P.den (P.V.smul_mem _ (P.lin_mem _))) (P.V.smul_mem _ L.mem)
  have val (x : X) (t : k) (hx : q x = param (some b) t) :
      g x = L.l x * j ((t-a)*(t-d)) := by
    simp only [g,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      (L.scale x t hx).2.1,(L.scale x t hx).2.2,map_mul,map_sub,map_add]
    ring
  have gh (x : X) : g x = 0 ↔ q x = param (some b) a ∨ q x = param (some b) d := by
    by_cases hx : q x = some b
    · simp [hx,g,L.top _ hx,P.lin_finite _ hx,P.den_ne hx,Ne.symm (avoids _ a),Ne.symm (avoids _ d)]
    obtain ⟨t,e⟩ := fills hx
    rw [val _ _ e.symm,← e,(param_inj _).eq_iff,(param_inj _).eq_iff,mul_eq_zero,
      or_iff_right (L.scale _ _ e.symm).1,map_eq_zero_iff j j.injective,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  obtain ⟨c,hc,eq⟩ := P.proportional ((param_inj (some b)).ne ne) m gm h gh
  exact ⟨c,hc,fun x t hx => by rw [eq,val _ _ hx,mul_assoc]⟩

end ProjectionData
end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.ProjectionData.quadratic_chord
