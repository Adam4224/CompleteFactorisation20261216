module

public import BitCMGenericMaps
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The three leading coefficients of the duplication commutation identity
determine the affine map following Frobenius. -/
noncomputable section
namespace BitCMCompare
open Filter BitCMGenericMaps Polynomial
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000

private def obstruction (a b c d A B : k) : Polynomial k :=
  C (3*c^3*d)*X^6 +
  C (3*c^2*(a-c^2*A+3*d^2))*X^5 +
  C (9*c*(d^3+a*d+b-c^3*B)-6*c^3*d*A)*X^4 +
  C ((d^3+a*d+b)*(4*d) + (3*c*d^2+a*c)*(-2*c*A) + (3*c^2*d)*(-8*c*B+4*d*A) + c^3*(c*A^2+4*d*B) - (((d^2-a)^2-8*b*d) + (6*c^2*d^2-2*c^2*a)*A + (4*c^3*d)*B))*X^3 +
  C ((d^3+a*d+b)*(-2*c*A) + (3*c*d^2+a*c)*(-8*c*B+4*d*A) + (3*c^2*d)*(c*A^2+4*d*B) - ((4*c*d*(d^2-a)-8*b*c)*A + (6*c^2*d^2-2*c^2*a)*B))*X^2 +
  C ((d^3+a*d+b)*(-8*c*B+4*d*A) + (3*c*d^2+a*c)*(c*A^2+4*d*B) - (((d^2-a)^2-8*b*d)*A + (4*c*d*(d^2-a)-8*b*c)*B))*X^1 +
  C ((d^3+a*d+b)*(c*A^2+4*d*B) - (((d^2-a)^2-8*b*d)*B))*X^0

private theorem expand_eval (a b c d A B x : k) :
    (obstruction a b c d A B).eval x =
      ((c*x+d)^3+a*(c*x+d)+b) * (c*((x^2-A)^2-8*B*x)+4*d*(x^3+A*x+B)) -
      ((c*x+d)^2-a)^2*(x^3+A*x+B)+8*b*(c*x+d)*(x^3+A*x+B) := by
  simp only [obstruction,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  ring

private theorem extract (three : (3:k) ≠ 0) (a b c d A B : k) (cn : c ≠ 0)
    (h : obstruction a b c d A B = 0) : d = 0 ∧ a = c^2*A ∧ b = c^3*B := by
  have eq (n : ℕ) : (obstruction a b c d A B).coeff n = 0 := by rw [h,coeff_zero]
  have top : 3*c^3*d = 0 := by
    have t := eq 6
    simp only [obstruction,coeff_add,coeff_C_mul_X_pow] at t
    simpa using t
  have dz := (mul_eq_zero.mp top).resolve_left (mul_ne_zero three (pow_ne_zero _ cn))
  subst d
  have mid : 3*c^2*(a-c^2*A) = 0 := by
    have t := eq 5
    simp only [obstruction,coeff_add,coeff_C_mul_X_pow] at t
    simpa using t
  have low : 9*c*(b-c^3*B) = 0 := by
    have t := eq 4
    simp only [obstruction,coeff_add,coeff_C_mul_X_pow] at t
    simpa using t
  have nine : (9:k) ≠ 0 := by rw [show (9:k) = 3*3 by ring]; exact mul_ne_zero three three
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp mid).resolve_left (mul_ne_zero three (pow_ne_zero _ cn))),
    sub_eq_zero.mp ((mul_eq_zero.mp low).resolve_left (mul_ne_zero nine cn))⟩

theorem compare {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Infinite k] [CharP k p]
    (two : (2:k) ≠ 0) (three : (3:k) ≠ 0) (a b c d : k) (cn : c ≠ 0)
    (h : ∀ᶠ x in cofinite, 4 * ((c*x^p+d)^3+a*(c*x^p+d)+b) * (c*(D a b x)^p+d) =
      ((c*x^p+d)^2-a)^2-8*b*(c*x^p+d)) :
    d = 0 ∧ a = c^2*a^p ∧ b = c^3*b^p := by
  apply extract three a b c d (a^p) (b^p) cn
  by_contra nz
  have avoid := (frobenius_inj k p).tendsto_cofinite.eventually
    (eventually_eval_ne_zero_cofinite nz)
  obtain ⟨x,good,hx,notroot⟩ := ((generic a b two three).1.and (h.and avoid)).exists
  have four : (4:k) ≠ 0 := by rw [show (4:k) = 2*2 by ring]; exact mul_ne_zero two two
  have eq : D a b x * (4*(x^3+a*x+b)) = (x^2-a)^2-8*b*x :=
    div_mul_cancel₀ _ (mul_ne_zero four good.1)
  have f := congrArg (frobenius k p) eq
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat] at f
  simp only [frobenius_def] at f
  apply notroot
  rw [frobenius_def,expand_eval]
  linear_combination ((x^p)^3+a^p*x^p+b^p) * hx - c*((c*x^p+d)^3+a*(c*x^p+d)+b)*f

end BitCMCompare
#print axioms BitCMCompare.compare
