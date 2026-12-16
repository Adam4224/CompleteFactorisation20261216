module

public import BitGenusCMDense

@[expose] public section

/-! The finite family of level-sixteen differentials separates tangent vectors. -/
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


theorem separating (T : N.Frame) {v : V} (h : N.Tests v 0) : v = 0 := by
  let f := weighted 1 N.f.unitary
  have hf : Entire f := degree_one N.f
  have e (z : V) : dir f v z = π * inner ℂ z v * f z := by
    have c : IsClosed {x | dir f v x = π * inner ℂ x v * f x} :=
      isClosed_eq (hf.dir_continuous v)
        ((continuous_const.mul (continuous_id.inner continuous_const)).mul hf.continuous)
    refine closure_minimal ?_ c (rational_dense L z)
    intro x hx
    have a := (degree_one N.f).connection v x
    have b := h.zero T hx
    unfold d at b
    rw [b,mul_zero,Nat.cast_one,one_mul,eq_comm,sub_eq_zero] at a
    exact a
  by_contra ne
  have u : f 0 ≠ 0 := by
    rw [show f 0 = N.f.val 0 by unfold f; rw [weighted,pow_one,mul_comm,N.f.unweight]]
    exact N.nonzero
  let g (t : ℂ) := (π:ℂ) * inner ℂ v v * f (t • v)
  have dg : Differentiable ℂ g :=
    (hf.line _ (differentiable_id.smul_const v)).const_mul _
  have ug : g 0 ≠ 0 := by
    unfold g
    rw [zero_smul]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero)
      (inner_self_ne_zero.mpr ne)) u
  apply conj_obstruction
  refine (((hf.direction v).line _ (differentiable_id.smul_const v) 0).div (dg 0) ug
    ).congr_of_eventuallyEq ?_
  filter_upwards [(dg 0).continuousAt.eventually_ne ug] with t ht
  simp only [Pi.div_apply,id_eq,e,inner_smul_left]
  apply (eq_div_iff ht).mpr
  unfold g
  ring

end Normalized
end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.Normalized.separating
