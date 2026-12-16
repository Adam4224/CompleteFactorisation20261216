module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Coefficient extraction before reduction and the shape of a degree-p
rational function with vanishing Wronskian after reduction. -/
noncomputable section
namespace BitCMCartier
open Polynomial

theorem coeff {A k : Type} [CommRing A] [IsDomain A] [CharZero A] [Field k]
    (r : A →+* k) {p : ℕ} (hp : 2 ≤ p) (P Q W : Polynomial A)
    (h : derivative P * Q - P * derivative Q = C (p : A) * W) {q : k}
    (qn : q ≠ 0) (hQ : Q.map r = C q) :
    (W.map r).coeff (p-1) = (P.map r).coeff p * q := by
  have pos : 1 ≤ p := by omega
  have der : derivative (P * Q^(p-1)) =
      C (p : A) * ((W + P * derivative Q) * Q^(p-2)) := by
    rw [derivative_mul,derivative_pow,Nat.cast_sub pos,Nat.cast_one,map_sub,map_one,
      show p-1-1 = p-2 by omega,show Q^(p-1) = Q * Q^(p-2) by
        rw [← pow_succ',show p-2+1 = p-1 by omega]]
    linear_combination Q^(p-2) * h
  have eq := congrArg (fun F : Polynomial A => F.coeff (p-1)) der
  rw [coeff_derivative,coeff_C_mul,Nat.sub_add_cancel pos,Nat.cast_sub pos,Nat.cast_one,
    sub_add_cancel,mul_comm _ (p:A)] at eq
  have cancel := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : p ≠ 0) : (p:A) ≠ 0) eq
  have mapped := congrArg r cancel
  rw [← coeff_map,← coeff_map,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_mul,
    Polynomial.map_add,Polynomial.map_mul,← derivative_map,Polynomial.map_pow,hQ] at mapped
  simp only [derivative_C,mul_zero,add_zero,← map_pow,coeff_mul_C] at mapped
  rw [show q^(p-1)=q^(p-2)*q by rw [← pow_succ,show p-2+1=p-1 by omega]] at mapped
  apply mul_right_cancel₀ (pow_ne_zero (p-2) qn)
  exact mapped.symm.trans (by ring)

private theorem euler_degree {k : Type} [Field k] (P : Polynomial k) :
    (X * derivative P).natDegree ≤ P.natDegree := by
  by_cases h : P.natDegree = 0
  · rw [derivative_of_natDegree_zero h,mul_zero,natDegree_zero]
    exact Nat.zero_le _
  have b := natDegree_derivative_le P
  apply natDegree_mul_le.trans
  rw [natDegree_X]
  omega

private theorem euler_coeff {k : Type} [Field k] (P : Polynomial k) (n : ℕ) :
    (X * derivative P).coeff n = P.coeff n * (n : k) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]

private theorem degree_cast {k : Type} [Field k] {P Q : Polynomial k}
    (hp : P ≠ 0) (hq : Q ≠ 0) (wr : derivative P * Q - P * derivative Q = 0) :
    (P.natDegree : k) = (Q.natDegree : k) := by
  have e : (X * derivative P) * Q = P * (X * derivative Q) := by
    rw [mul_assoc,sub_eq_zero.mp wr,mul_left_comm]
  have c := congrArg (fun F : Polynomial k => F.coeff (P.natDegree + Q.natDegree)) e
  rw [coeff_mul_add_eq_of_natDegree_le (euler_degree P) le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl (euler_degree Q),euler_coeff,euler_coeff,
    ← leadingCoeff,← leadingCoeff] at c
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
  linear_combination c

theorem affine {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (P Q : Polynomial k) (hne : Q ≠ 0) (dp : P.natDegree ≤ p) (dq : Q.natDegree < p)
    (wr : derivative P * Q - P * derivative Q = 0) (nc : ∀ c : k, P ≠ C c * Q) :
    ∃ a b : k, a ≠ 0 ∧ P = C a * X^p + C b ∧ Q = C (Q.coeff 0) := by
  let c := P.coeff Q.natDegree / Q.leadingCoeff
  let R := P - C c * Q
  have nz : R ≠ 0 := sub_ne_zero.mpr (nc c)
  have cancel : R.coeff Q.natDegree = 0 := by
    rw [show R = P - C c * Q from rfl,coeff_sub,coeff_C_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hne)).symm
  have ne : R.natDegree ≠ Q.natDegree := by
    intro eq
    exact (leadingCoeff_ne_zero.mpr nz) (by rw [leadingCoeff,eq,cancel])
  have wrR : derivative R * Q - R * derivative Q = 0 := by
    unfold R
    rw [derivative_sub,derivative_C_mul]
    linear_combination wr
  have modEq := degree_cast nz hne wrR
  have bound : R.natDegree ≤ max P.natDegree Q.natDegree :=
    (natDegree_sub_le _ _).trans (max_le_max_left _ (natDegree_C_mul_le c Q))
  have top : R.natDegree = p := by
    by_contra neq
    have lt : R.natDegree < p := by omega
    exact ne (CharP.natCast_injOn_Iio k p lt dq modEq)
  have topP : P.natDegree = p := by omega
  have zero : Q.natDegree = 0 := by
    rw [top,CharP.cast_eq_zero] at modEq
    exact CharP.natCast_injOn_Iio k p dq (by change 0 < p; omega) (by simpa using modEq.symm)
  have der : derivative P = 0 := by
    rw [derivative_of_natDegree_zero zero,mul_zero,sub_zero] at wr
    exact (mul_eq_zero.mp wr).resolve_right hne
  have nonzero : P.coeff p ≠ 0 := by
    rw [← topP,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr (by simpa using nc 0)
  refine ⟨P.coeff p,P.coeff 0,nonzero,?_,eq_C_of_natDegree_eq_zero zero⟩
  ext n
  rw [coeff_add,coeff_C_mul_X_pow,coeff_C]
  by_cases np : n = p
  · subst n
    simp [show p ≠ 0 by omega]
  by_cases no : n = 0
  · rw [ite_eq_right np,ite_eq_left no,zero_add,no]
  rw [ite_eq_right np,ite_eq_right no,add_zero]
  by_cases gt : p < n
  · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have d := euler_coeff P n
  rw [der,mul_zero,coeff_zero] at d
  exact (mul_eq_zero.mp d.symm).resolve_right (fun hn =>
    no (CharP.natCast_injOn_Iio k p (by change n < p; omega) (by change 0 < p; omega)
      (by simpa using hn)))

end BitCMCartier
#print axioms BitCMCartier.coeff
#print axioms BitCMCartier.affine
