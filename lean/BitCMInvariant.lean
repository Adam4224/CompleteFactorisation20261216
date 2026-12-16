module

public import BitCMCartier
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.ComputeDegree

@[expose] public section

/-! Comparing the divided differential equation and the Hasse invariant. -/
noncomputable section
namespace BitCMInvariant
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {k : Type} [Field k]

theorem monic (a b : k) : (X^3 + C a * X + C b : Polynomial k) ≠ 0 := by
  intro e
  have := congrArg (fun P : Polynomial k => P.coeff 3) e
  simp [coeff_X_pow] at this

private theorem square_coeff [IsAlgClosed k] {P Q : Polynomial k} {c : k}
    (e : P^2 = C c * Q^2) (i : ℕ) : (P.coeff i)^2 = c*(Q.coeff i)^2 := by
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  rw [← hd,map_pow,← mul_pow] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h <;>
    simp only [h,coeff_neg,neg_sq,coeff_C_mul,mul_pow,hd]

theorem compare {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] (odd : Odd p)
    (a b c q t : k) (cn : c ≠ 0) (qn : q ≠ 0) (ac : a = c^2*a^p) (bc : b = c^3*b^p)
    (P Q W : Polynomial k) (ep : P = C (c*q) * X^p) (eq : Q = C q)
    (val : W.coeff (p-1) = P.coeff p * q)
    (wr : C (t^2) * W^2 * (X^3+C a*X+C b) = Q * (P^3+C a*P*Q^2+C b*Q^3)) :
    t^2 = c * (((X^3+C a*X+C b)^((p-1)/2) : Polynomial k).coeff (p-1))^2 := by
  let G := (X^3+C a*X+C b : Polynomial k)
  have g := monic a b
  have d : 2*((p-1)/2)+1=p := by obtain ⟨m,hm⟩ := odd;omega
  have form : Q * (P^3+C a*P*Q^2+C b*Q^3) = C (c^3*q^4)*G^p := by
    unfold G
    rw [ep,eq,add_pow_char,add_pow_char,mul_pow (C a),show (X^3:Polynomial k)^p = (X^p)^3 from pow_right_comm _ _ _]
    simp only [map_mul,map_pow]
    have x : C a = C c^2*(C a)^p := by simpa only [map_mul,map_pow] using congrArg (C (R:=k)) ac
    have y : C b = C c^3*(C b)^p := by simpa only [map_mul,map_pow] using congrArg (C (R:=k)) bc
    linear_combination (C c * C q^4 * X^p)*x + (C q^4)*y
  have id : (C t * W)^2 = C (c^3*q^4) * (G^((p-1)/2))^2 := by
    apply mul_right_cancel₀ g
    rw [mul_pow,← map_pow,wr,form]
    change _ = _ * G
    rw [mul_assoc,← pow_mul,← pow_succ, Nat.mul_comm ((p-1)/2) 2,d]
  rw [ep,coeff_C_mul_X_pow,ite_eq_left rfl] at val
  have result := square_coeff id (p-1)
  rw [coeff_C_mul,val] at result
  apply mul_right_cancel₀ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero cn qn) qn))
  change _ = c * ((G^((p-1)/2)).coeff (p-1))^2 * _
  linear_combination result
end BitCMInvariant
set_option linter.hashCommand false in
#print axioms BitCMInvariant.compare
