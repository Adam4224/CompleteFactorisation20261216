module

public import BitGenusCMProportional

@[expose] public section

/-! The Riemann addition formula on a unimodular complex surface.
The scalar is determined up to sign by finite Fourier inversion. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500
open Real Periods

namespace Riemann
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic} (f : L.Section ε)

@[simp] theorem half_zero : half 0 = 0 := smul_zero _
@[simp] theorem s_zero : s 0 = 0 := by simp [s]

theorem twice :
    ∑ t, G f (r 0 (L.ι (L.rep t))) = 16 * P f 0 := by
  let H (w : Characteristic) := P f (fun i => (0 : Four) i + half (L.ι (L.rep w)))
  have expand (t : Characteristic) : G f (r 0 (L.ι (L.rep t))) =
      ∑ w, phase (L.ι (L.rep w)) (L.ι (L.rep t)) * H w := by
    rw [G,← L.sum_shift _ (T_period f _) (L.rep t)]
    apply Finset.sum_congr rfl
    intro w _
    rw [T,map_add,r_r,s_r,s_zero,sub_zero,phase_add,phase_diag,mul_one]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,L.sum_phase,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp [H]
  rfl

theorem addition (hf : f.val 0 ≠ 0) :
    ∃ c : ℂ, c^2 = 16 ∧ ∀ z, G f z = c * P f z := by
  obtain ⟨c,hc⟩ := proportional f hf
  refine ⟨c,?_,hc⟩
  have e := twice f
  simp_rw [hc] at e
  have h := hc 0
  simp only [G,T,s_zero,phase_zero',one_mul] at h
  rw [← Finset.mul_sum,h,← mul_assoc,← sq] at e
  apply mul_right_cancel₀ _ e
  simp [P,Section.unitary,hf]

end Riemann
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Riemann.addition
