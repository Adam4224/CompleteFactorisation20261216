module

public import BitGenusCMResidues

@[expose] public section

/-! Unitary translations, holomorphy after removing the Gaussian
and descent to the one-dimensional space of principal sections. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
open Real Periods


def τ (a : V) (F : V → ℂ) (z : V) := phase a (-z) * F (z+a)

theorem τ_mul (a b : V) (F : V → ℂ) (z : V) :
    τ a (τ b F) z = phase a b * τ (a+b) F z := by
  have h : phase b (-a) = phase a b := by rw [phase_neg',phase_swap a b,inv_inv]
  rw [τ,τ,τ,neg_add,phase_add',h,phase_add,add_assoc]
  ring

theorem τ_comm (a b : V) (F : V → ℂ) (z : V) :
    τ a (τ b F) z = phase a b ^ 2 * τ b (τ a F) z := by
  rw [τ_mul,τ_mul,add_comm b a,phase_swap a b]
  field_simp [phase_ne]

@[simp] theorem τ_zero (F : V → ℂ) : τ 0 F = F := by funext z; simp [τ]

theorem τ_cancel (a : V) (F : V → ℂ) (z : V) : τ a (τ (-a) F) z = F z := by
  rw [τ_mul,phase_neg',phase_diag,inv_one,add_neg_cancel,τ_zero,one_mul]

def Hol (F : V → ℂ) : Prop :=
  Continuous (fun z => weight z * F z) ∧
  ∀ g : ℂ → V, Differentiable ℂ g → Differentiable ℂ (fun x => weight (g x) * F (g x))

theorem τ_weight (a : V) (F : V → ℂ) (z : V) :
    weight z * τ a F z = kernel (-a) z * (weight (z+a) * F (z+a)) := by
  have e : kernel (-a) z * automorphy a z = 1 := by
    rw [kernel,automorphy,← Complex.exp_add,inner_neg_left,inner_neg_left,
      inner_neg_right,neg_neg,show (π:ℂ) * (-inner ℂ a z - inner ℂ a a / 2)
      + π * (inner ℂ a z + inner ℂ a a / 2) = 0 by ring,Complex.exp_zero]
  rw [τ,phase_neg']
  field_simp [phase_ne]
  linear_combination -F (z+a) * (kernel (-a) z * weight_add z a + weight z * e)

theorem Hol.translate {F : V → ℂ} (h : Hol F) (a : V) : Hol (τ a F) := by
  constructor
  · simp_rw [τ_weight]
    have hc : Continuous (fun z => kernel (-a) z) := by unfold kernel; fun_prop
    exact hc.mul (h.1.comp (continuous_id.add continuous_const))
  · intro g dg
    simp_rw [τ_weight]
    have d := (innerSL ℂ (-a)).differentiable.comp dg
    exact (((d.sub_const (inner ℂ (-a) (-a) / 2)).const_mul (π:ℂ)).cexp).mul
      (h.2 _ (dg.add_const _))

theorem Hol.sum {I : Type} [Fintype I] (c : I → ℂ) {F : I → V → ℂ} (h : ∀ i, Hol (F i)) :
    Hol (fun z => ∑ i, c i * F i z) := by
  constructor
  · simp_rw [Finset.mul_sum,mul_left_comm (weight _) (c _)]
    exact continuous_finsetSum _ fun i _ => continuous_const.mul (h i).1
  · intro g dg
    simp_rw [Finset.mul_sum,mul_left_comm (weight _) (c _)]
    exact Differentiable.fun_sum fun i _ => ((h i).2 g dg).const_mul _

namespace Periods
variable {M : Type} [AddCommGroup M] {L : Periods M} {ε : Characteristic}

def of_unitary {F : V → ℂ} (h : Hol F) (e : ∀ m z, τ (L.ι m) F z = L.χ ε m * F z) :
    L.Section ε where
  val z := weight z * F z
  continuous := h.1
  lines := h.2
  automorphic m z := by
    have a := e m z
    rw [τ,phase_neg'] at a
    replace a := congrArg (phase (L.ι m) z * ·) a
    rw [mul_inv_cancel_left₀ (phase_ne _ _)] at a
    rw [a,multiplier]
    linear_combination L.χ ε m * F z * weight_add z (L.ι m)

theorem proportional_unitary (f : L.Section ε) (hf : f.val 0 ≠ 0) {F : V → ℂ} (h : Hol F)
    (e : ∀ m z, τ (L.ι m) F z = L.χ ε m * F z) :
    ∃ c : ℂ, ∀ z, F z = c * f.unitary z := by
  obtain ⟨c,hc⟩ := (of_unitary h e).proportional f hf
  refine ⟨c,fun z => ?_⟩
  apply mul_right_cancel₀ (weight_ne z)
  rw [mul_comm (F z),mul_assoc c,f.unweight]
  exact hc z

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.proportional_unitary
