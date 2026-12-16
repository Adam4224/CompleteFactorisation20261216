module

public import BitGenusCMSeparating

@[expose] public section

/-! Integral tangent vectors and two dual tests. Successive normalization avoids choosing coordinates on the reduction. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8500
open Real Periods

namespace Periods
open Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

variable {O : ValuationSubring ℂ}

namespace Normalized
variable (N : L.Normalized O)


abbrev Probe := Digits 4

variable {N}
namespace Frame

def probe (T : N.Frame) (i : Probe) : V →ₗ[ℂ] ℂ :=
  (N.wave_level T.two (by decide : Even 4) i).hol.grad 0

theorem normalize (T : N.Frame) {x : V} (hx : x ≠ 0) :
    ∃ (c : ℂ) (i : Probe), N.Tests (c • x) 1 ∧ T.probe i (c • x) = 1 := by
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => O.valuation (T.probe i x)) Finset.univ_nonempty
  have ne : T.probe i x ≠ 0 := by
    intro e
    apply hx
    apply N.separating T
    intro t
    have h := hm t (Finset.mem_univ _)
    rw [e,map_zero] at h
    exact h
  refine ⟨(T.probe i x)⁻¹,i,fun j => ?_,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ne]⟩
  change O.valuation (T.probe j _) ≤ 1
  rw [map_smul,smul_eq_mul,map_mul,map_inv₀]
  refine (mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ _)) zero_le).trans ?_
  rw [inv_mul_cancel₀ (mt (Valuation.zero_iff _).mp ne)]

theorem perpendicular (f : V →ₗ[ℂ] ℂ) : ∃ v, v ≠ 0 ∧ f v = 0 := by
  let a : V := WithLp.toLp 2 ![1,0]
  let b : V := WithLp.toLp 2 ![0,1]
  by_cases e : f a = 0
  · exact ⟨a,fun h => one_ne_zero (show (1:ℂ) = 0 from congrArg (fun x : V => x 0) h),e⟩
  refine ⟨f a • b - f b • a,fun h => e ?_,by rw [map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,mul_comm,sub_self]⟩
  have r : f a * 1 - f b * 0 = 0 := congrArg (fun x : V => x 1) h
  simpa using r

theorem axes (T : N.Frame) :
    ∃ (u v : V) (i j : Probe), N.Tests u 1 ∧ N.Tests v 1 ∧
      T.probe i u = 1 ∧ T.probe i v = 0 ∧ T.probe j u = 0 ∧ T.probe j v = 1 := by
  obtain ⟨a,ha,_⟩ := perpendicular 0
  obtain ⟨c,i,hc,hi⟩ := T.normalize ha
  obtain ⟨b,hb,hbi⟩ := perpendicular (T.probe i)
  obtain ⟨d,j,hd,hj⟩ := T.normalize hb
  let r := T.probe j (c • a)
  have h₀ : T.probe i (d • b) = 0 := by rw [map_smul,hbi,smul_zero]
  refine ⟨c • a - r • (d • b),d • b,i,j,fun t => ?_,hd,?_,h₀,?_,hj⟩
  · change O.valuation (T.probe t _) ≤ 1
    rw [map_sub,map_smul _ r,smul_eq_mul]
    apply O.valuation.map_sub_le (hc t)
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_right (show O.valuation r ≤ 1 from hc j) zero_le).trans
      (by rw [one_mul]; exact hd t)
  · rw [map_sub,map_smul _ r,hi,h₀,smul_zero,sub_zero]
  · rw [map_sub,map_smul _ r,hj,smul_eq_mul,mul_one]; exact sub_self _
end Frame

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.Frame.axes
