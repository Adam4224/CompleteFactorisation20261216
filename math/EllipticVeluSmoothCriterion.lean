module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Astra 6.2. A rational Vélu abscissa of degree prime to the field
characteristic forces the target cubic to be squarefree once the
ordinate is the source ordinate times its derivative and the cleared
curve equation is known. -/
noncomputable section
namespace EllipticVeluSmoothCriterion
open Polynomial
open scoped Polynomial
set_option maxHeartbeats 6000000

variable {K : Type*} [Field K]

private theorem dvd_of_squares {S Q W : K[X]} (source : Squarefree S) (q0 : Q≠0)
    (h : Q^2∣S*W^2) : Q∣W := by
  classical
  letI : GCDMonoid K[X] := EuclideanDomain.gcdMonoid _
  let g := GCDMonoid.gcd W Q
  let q := Q/g
  let w := W/g
  have g0 : g≠0 := gcd_ne_zero_of_right q0
  have qr : Q=g*q := (EuclideanDomain.mul_div_cancel' g0 (GCDMonoid.gcd_dvd_right W Q)).symm
  have wr : W=g*w := (EuclideanDomain.mul_div_cancel' g0 (GCDMonoid.gcd_dvd_left W Q)).symm
  have cop : IsCoprime q w := (isCoprime_div_gcd_div_gcd q0).symm
  have reduced : q^2∣ S*w^2 := by
    rw [qr,wr,mul_pow,mul_pow,mul_left_comm S (g^2),mul_dvd_mul_iff_left (pow_ne_zero 2 g0)] at h
    exact h
  have square : q^2∣S := (cop.pow (m:=2) (n:=2)).dvd_of_dvd_mul_right reduced
  have unit : IsUnit q := source q (by rwa [pow_two] at square)
  rw [qr,wr]
  exact mul_dvd_mul_left g unit.dvd

def wronskian (N D : K[X]) : K[X] :=
  derivative N*D-N*derivative D

def cubicNumerator (A B : K) (N D : K[X]) : K[X] :=
  N^3+C A*N*D^2+C B*D^3

theorem no_repeated_root {S N D : K[X]} {A B r : K}
    (source : Squarefree S) (coprime : IsCoprime N D)
    (dominant : D.natDegree<N.natDegree) (degreeUnit : (N.natDegree:K)≠0)
    (equation : S*(wronskian N D)^2=D*cubicNumerator A B N D)
    (root : r^3+A*r+B=0) (critical : 3*r^2+A=0) : False := by
  classical
  let Q := N-C r*D
  have qdeg : Q.natDegree=N.natDegree := by
    apply natDegree_sub_eq_left_of_natDegree_lt
    exact (natDegree_C_mul_le r D).trans_lt dominant
  have qp : 0<Q.natDegree := by rw [qdeg]; omega
  have q0 : Q≠0 := by intro zero; rw [zero,natDegree_zero] at qp; omega
  have qcop : IsCoprime Q D := by
    simpa only [Q,sub_eq_add_neg,neg_mul] using coprime.add_mul_right_left (z:= -C r)
  have a : A= -(3*r^2) := by linear_combination critical
  have b : B=2*r^3 := by linear_combination root-r*critical
  have factor : cubicNumerator A B N D=Q^2*(N+C (2*r)*D) := by
    rw [a,b]
    simp only [cubicNumerator,Q,map_mul,map_neg,map_pow,map_ofNat]
    ring
  have sqdvd : Q^2∣S*(wronskian N D)^2 := by
    rw [equation,factor]
    exact ⟨D*(N+C (2*r)*D),by ring⟩
  have w : Q∣wronskian N D := dvd_of_squares source q0 sqdvd
  have rew : wronskian N D=derivative Q*D-Q*derivative D := by
    simp only [wronskian,Q,map_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  rw [rew] at w
  have qder : Q∣derivative Q := by
    apply qcop.dvd_of_dvd_mul_right
    simpa only [sub_add_cancel] using dvd_add w (dvd_mul_right Q (derivative D))
  have dz : derivative Q=0 := by
    by_contra nonzero
    exact (Nat.not_le_of_gt (natDegree_derivative_lt qp.ne')) (natDegree_le_of_dvd qder nonzero)
  have cn := coeff_derivative Q (Q.natDegree-1)
  have succ : Q.natDegree-1+1=Q.natDegree := by omega
  rw [dz,coeff_zero,succ,coeff_natDegree] at cn
  have cnat : ((Q.natDegree-1:ℕ):K)+1=(Q.natDegree:K) := by
    calc
      _ = (((Q.natDegree-1)+1:ℕ):K) := by rw [Nat.cast_add,Nat.cast_one]
      _ = _ := congrArg (fun n : ℕ => (n:K)) succ
  rw [cnat] at cn
  have unit : (Q.natDegree:K)≠0 := by rw [qdeg]; exact degreeUnit
  exact (mul_ne_zero (leadingCoeff_ne_zero.mpr q0) unit) cn.symm

theorem discriminant_ne_zero {A B : K} (two : (2:K)≠0) (three : (3:K)≠0)
    (simple : ∀ r : K,r^3+A*r+B=0 → 3*r^2+A≠0) : 4*A^3+27*B^2≠0 := by
  intro zero
  by_cases a0 : A=0
  · have b0 : B=0 := by
      have z : (3:K)^3*B^2=0 := by rw [a0] at zero; linear_combination zero
      by_contra b0
      exact (mul_ne_zero (pow_ne_zero 3 three) (pow_ne_zero 2 b0)) z
    exact simple 0 (by simp [a0,b0]) (by simp [a0])
  let r := (-(3*B))/(2*A)
  have divide : (2:K)*A≠0 := mul_ne_zero two a0
  have eq : (2*A)*r= -(3*B) := by
    rw [show r=(-(3*B))/(2*A) from rfl,mul_div_cancel₀ _ divide]
  have e : 3*r^2+A=0 := by
    apply (mul_right_injective₀ (pow_ne_zero 2 divide))
    calc
      (2*A)^2*(3*r^2+A) = 3*((2*A)*r)^2+4*A^3 := by ring
      _ = (2*A)^2*0 := by rw [eq]; linear_combination zero
  have root : r^3+A*r+B=0 := by
    apply (mul_eq_zero.mp ?_).resolve_left three
    linear_combination r*e+eq
  exact simple r root e

end EllipticVeluSmoothCriterion
set_option linter.hashCommand false in
#print axioms EllipticVeluSmoothCriterion.no_repeated_root
set_option linter.hashCommand false in
#print axioms EllipticVeluSmoothCriterion.discriminant_ne_zero
