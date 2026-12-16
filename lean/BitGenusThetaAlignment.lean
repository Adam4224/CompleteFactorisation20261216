module

public import BitGenusThetaYPatch

@[expose] public section

/-! Align the signs of two odd sections by testing their sum against
a third. The argument works over the larger coefficient field. -/
noncomputable section
namespace BitGenusTheta
open Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8500
variable {X k K : Type} [Field k] [Field K]

theorem odd_align {a b c : K} (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    {s t : K} (hs : s^2 * (b-a)^2 = (b-c)^2) (ht : t^2 * (a-b)^2 = (a-c)^2)
    {z u v d : K} (hu : u^2 = d*(z-a)^2) (hv : v^2 = d*(z-b)^2)
    (hw : (s*u+t*v)^2 = d*(z-c)^2) (two : (2 : K) ≠ 0) :
    (s * ((b-a)/(b-c))) ^ 2 = 1 ∧ (t * ((a-b)/(a-c))) ^ 2 = 1 ∧
    s * ((b-a)/(b-c)) * u * (z-b) = t * ((a-b)/(a-c)) * v * (z-a) := by
  have nac := sub_ne_zero.mpr ca.symm
  have nbc := sub_ne_zero.mpr cb.symm
  have nab := sub_ne_zero.mpr ba.symm
  have nba := sub_ne_zero.mpr ba
  let r := (b-c)/(b-a)
  let l := (a-c)/(a-b)
  have nr : r ≠ 0 := div_ne_zero nbc nba
  have nl : l ≠ 0 := div_ne_zero nac nab
  have es : s^2 = r^2 := by unfold r;rw [div_pow,eq_div_iff (pow_ne_zero _ nba)];exact hs
  have et : t^2 = l^2 := by unfold l;rw [div_pow,eq_div_iff (pow_ne_zero _ nab)];exact ht
  have e : z-c = r*(z-a) + l*(z-b) := by
    unfold r l
    field_simp
    ring
  have pu : (s*u)^2 = d*(r*(z-a))^2 := by rw [mul_pow,es,hu];ring
  have pv : (t*v)^2 = d*(l*(z-b))^2 := by rw [mul_pow,et,hv];ring
  have eq : (s*u)*(t*v) = d*(r*(z-a))*(l*(z-b)) := by
    rw [e,add_sq,add_sq,pu,pv] at hw
    apply mul_left_cancel₀ two
    linear_combination hw
  have h : s*u*(l*(z-b)) = t*v*(r*(z-a)) := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    linear_combination (l*(z-b))^2 * pu + (r*(z-a))^2 * pv - 2*(l*(z-b))*(r*(z-a)) * eq
  rw [show (b-a)/(b-c) = r⁻¹ by unfold r;rw [inv_div],
      show (a-b)/(a-c) = l⁻¹ by unfold l;rw [inv_div]]
  refine ⟨by rw [mul_pow,es,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ nr)],
    by rw [mul_pow,et,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ nl)],?_⟩
  field_simp
  linear_combination h

end BitGenusTheta
set_option linter.hashCommand false in
#print axioms BitGenusTheta.odd_align
