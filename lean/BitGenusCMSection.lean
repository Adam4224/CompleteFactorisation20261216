module

public import BitGenusCMGaussian

@[expose] public section

/-! Construct a nontrivial symmetric theta section on every surface.
Averaging the values at zero over the characteristics gives a strictly
positive real Gaussian sum, so no genericity condition is required. -/
noncomputable section
namespace BitGenusCM
open Module
open scoped Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

namespace Periods
variable {M : Type} [AddCommGroup M] (L : Periods M)

open Real

def automorphy (a z : V) := Complex.exp ((π:ℂ) * (inner ℂ a z + inner ℂ a a / 2))
def multiplier (ε : Characteristic) (a : M) (z : V) := L.χ ε a * automorphy (L.ι a) z

theorem χ_ne (ε : Characteristic) (x : M) : L.χ ε x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [χ_norm]; norm_num)

theorem multiplier_ne (ε : Characteristic) (x : M) (z : V) : L.multiplier ε x z ≠ 0 :=
  mul_ne_zero (L.χ_ne ε x) (Complex.exp_ne_zero _)

theorem commutator (x y : M) :
    inner ℂ (L.ι x) (L.ι y) - inner ℂ (L.ι y) (L.ι x) =
      2 * (L.dual x y : ℂ) * Complex.I := by
  have h : (inner ℂ (L.ι x) (L.ι y)).im = _ := L.integral x y
  rw [← inner_conj_symm (L.ι y) (L.ι x)]
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,h,Complex.sub_re,Complex.sub_im,
    Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,
    show (2:ℂ).re = 2 from rfl,show (2:ℂ).im = 0 from rfl] <;> ring

theorem kernel_add (x a : M) (z : V) :
    kernel (L.ι (x+a)) (z+L.ι a) =
      kernel (L.ι x) z * automorphy (L.ι a) z * (-1:ℂ)^(L.dual x a) := by
  rw [kernel,kernel,automorphy,← Complex.exp_pi_mul_I,← Complex.exp_int_mul,
    ← Complex.exp_add,← Complex.exp_add,map_add]
  apply congrArg Complex.exp
  simp only [inner_add_left,inner_add_right]
  linear_combination ((π:ℂ)/2) * L.commutator x a

theorem term_add (ε : Characteristic) (x a : M) (z : V) :
    L.term ε (x+a) (z+L.ι a) = L.multiplier ε a z * L.term ε x z := by
  rw [term,term,multiplier,L.χ_add,L.kernel_add]
  have e : ((-1:ℂ)^(L.dual x a))^2 = 1 := by
    rw [← zpow_natCast,← zpow_mul,mul_comm,zpow_mul]
    norm_num
  linear_combination L.χ ε x * L.χ ε a * kernel (L.ι x) z * automorphy (L.ι a) z * e

theorem translate (ε : Characteristic) (a : M) (z : V) :
    L.theta ε (z+L.ι a) = L.multiplier ε a z * L.theta ε z := by
  rw [theta,theta,← (Equiv.addRight a).tsum_eq (fun x => L.term ε x (z+L.ι a)),
    ← tsum_mul_left]
  exact tsum_congr (fun x => L.term_add ε x a z)

theorem symmetric (ε : Characteristic) (z : V) : L.theta ε (-z) = L.theta ε z := by
  rw [theta,theta,← (Equiv.neg M).tsum_eq (fun x => L.term ε x (-z))]
  apply tsum_congr
  intro x
  change L.term ε (-x) (-z) = _
  simp only [term,χ_neg,kernel,map_neg,inner_neg_left,inner_neg_right,neg_neg]

theorem kernel_origin (v : V) :
    kernel v 0 = (Real.exp (-(π * ‖v‖^2 / 2)) : ℂ) := by
  rw [kernel,inner_zero_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_exp,
    Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  congr 1
  change (π:ℂ) * (0 - (‖v‖:ℂ)^2 / 2) = _
  ring

theorem sum_terms (x : M) :
    ∑ ε : Characteristic, L.term ε x 0 =
      (if ∃ y, x = y+y then (16:ℂ) else 0) * kernel (L.ι x) 0 := by
  simp only [term,← Finset.sum_mul,χ_sum]

theorem some_nonzero : ∃ ε, L.theta ε 0 ≠ 0 := by
  have h (ε : Characteristic) (_ : ε ∈ Finset.univ) :
      Summable (fun x => L.term ε x 0) := L.term_summable ε 0
  have hs : Summable (fun x => ∑ ε : Characteristic, L.term ε x 0) :=
    summable_sum (f := fun ε x => L.term ε x 0) h
  have pos : 0 < (∑ ε : Characteristic, L.theta ε 0).re := by
    unfold theta
    rw [← Summable.tsum_finsetSum (f := fun ε x => L.term ε x 0) h,Complex.re_tsum hs]
    apply (Complex.hasSum_re hs.hasSum).summable.tsum_pos _ (0 : M)
    · rw [L.sum_terms,kernel_origin]
      simp [show ∃ y : M, (0:M) = y+y from ⟨0,by simp⟩]
    · intro x
      rw [L.sum_terms,kernel_origin]
      split
      · rw [show (16 : ℂ) = ((16:ℝ) : ℂ) by norm_num,← Complex.ofReal_mul,Complex.ofReal_re]
        positivity
      · simp
  by_contra! vanish
  simp [vanish] at pos

theorem zeros_descend (ε : Characteristic) {z w : V}
    (h : L.proj z = L.proj w) : L.theta ε z = 0 ↔ L.theta ε w = 0 := by
  rw [← sub_eq_zero,← map_sub,L.proj_zero] at h
  obtain ⟨x,hx⟩ := h
  have eq : z = w + L.ι x := by rw [hx]; abel
  rw [eq,L.translate,mul_eq_zero,or_iff_right (L.multiplier_ne _ _ _)]

end Periods
end BitGenusCM
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.some_nonzero
set_option linter.hashCommand false in
#print axioms BitGenusCM.Periods.zeros_descend
