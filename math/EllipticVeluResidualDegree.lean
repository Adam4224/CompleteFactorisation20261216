module

public import EllipticVeluPolynomial

@[expose] public section

/-! Astra 6.2. The literal Vélu residual has no polynomial part at
infinity. Updating the first two coefficients of the rational abscissa
accounts for the factors 5 and 7 in the target equation. -/
noncomputable section
namespace EllipticVeluResidualDegree
open Polynomial
open EllipticVeluSmoothCriterion (wronskian cubicNumerator)
open EllipticVeluPolynomial (shortCubic)
open scoped Polynomial Classical BigOperators WeierstrassCurve.Affine
set_option maxHeartbeats 7500000
set_option maxRecDepth 15000

variable {K : Type*} [Field K]

def tail (D H : K[X]) (α β : K) : K[X] := X^2*H-(C α*X+C β)*D

def residual (A B α β : K) (D H : K[X]) : K[X] :=
  shortCubic A B*(wronskian (X*D+H) D)^2-
    D*cubicNumerator (A-5*α) (B-7*β) (X*D+H) D

private theorem wronskian_degree {D H : K[X]} (h : H.natDegree<D.natDegree) :
    (wronskian H D).natDegree≤2*D.natDegree-2 := by
  unfold wronskian
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases h0 : H.natDegree=0
    · rw [derivative_of_natDegree_zero h0,zero_mul,natDegree_zero]
      exact Nat.zero_le _
    · have hd := natDegree_derivative_le H
      exact natDegree_mul_le.trans (by omega)
  · have dd := natDegree_derivative_le D
    exact natDegree_mul_le.trans (by omega)

private theorem expansion (A B α β : K) (D H : K[X]) :
    let R := tail D H α β
    let J := wronskian H D
    residual A B α β D H =
      D^2*(2*X*wronskian R D-7*R*D)+
        2*(C A*X+C B)*D^2*J+shortCubic A B*J^2-
        3*X*D^2*H^2-D*H^3-C (A-5*α)*D^3*H := by
  simp only [residual,tail,wronskian,cubicNumerator,shortCubic,derivative_mul,derivative_pow,
    derivative_X,derivative_C,map_add,map_sub,map_mul,Nat.cast_ofNat,map_ofNat]
  ring

theorem proper {D H : K[X]} {A B α β : K}
    (h : H.natDegree<D.natDegree) (r : (tail D H α β).natDegree<D.natDegree) :
    (residual A B α β D H).natDegree<4*D.natDegree := by
  let d := D.natDegree
  have d0 : 0<d := by omega
  let R := tail D H α β
  let J := wronskian H D
  have j : J.natDegree≤2*d-2 := wronskian_degree h
  have w : (wronskian R D).natDegree≤2*d-2 := wronskian_degree r
  have boundR : R.natDegree<d := r
  have a : (C A*X+C B : K[X]).natDegree≤1 := by
    apply (natDegree_add_le _ _).trans
    rw [natDegree_C,max_eq_left (Nat.zero_le _)]
    exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
  have s : (shortCubic A B).natDegree≤3 := by
    unfold shortCubic
    have power : ((X:K[X])^3).natDegree=3 := by rw [natDegree_pow,natDegree_X,mul_one]
    have linear := (natDegree_C_mul_le A (X:K[X])).trans_eq natDegree_X
    have step : ((X:K[X])^3+C A*X).natDegree≤3 :=
      (natDegree_add_le _ _).trans (max_le power.le (linear.trans (by decide)))
    exact (natDegree_add_le _ _).trans (max_le step (by rw [natDegree_C]; decide))
  have scalar (n : ℕ) : (n:K[X]).natDegree=0 := natDegree_natCast n
  have d2 : (2:K[X]).natDegree=0 := by simpa only [Nat.cast_ofNat] using scalar 2
  have d3 : (3:K[X]).natDegree=0 := by simpa only [Nat.cast_ofNat] using scalar 3
  have d7 : (7:K[X]).natDegree=0 := by simpa only [Nat.cast_ofNat] using scalar 7
  have density (n : ℕ) : (D^n).natDegree=n*d := natDegree_pow D n
  have dR : ((D:K[X])*R).natDegree≤2*d-1 :=
    natDegree_mul_le.trans (by omega)
  have first : (D^2*(2*X*wronskian R D-7*R*D)).natDegree<4*d := by
    refine natDegree_mul_le.trans_lt ?_
    rw [density]
    have minus := natDegree_sub_le (2*X*wronskian R D) (7*R*D)
    have positive : (2*X*wronskian R D).natDegree≤2*d-1 := by
      apply natDegree_mul_le.trans
      apply (Nat.add_le_add_right (natDegree_mul_le (p:=(2:K[X])) (q:=X)) _).trans
      rw [d2,natDegree_X]
      omega
    have negative : (7*R*D).natDegree≤2*d-1 := by
      rw [mul_assoc,mul_comm R D]
      exact natDegree_mul_le.trans (by rw [d7]; omega)
    have total := minus.trans (max_le positive negative)
    omega
  have second : (2*(C A*X+C B)*D^2*J).natDegree<4*d := by
    refine natDegree_mul_le.trans_lt ?_
    have step := natDegree_mul_le (p:=(2*(C A*X+C B):K[X])) (q:=D^2)
    have pre := natDegree_mul_le (p:=(2:K[X])) (q:=C A*X+C B)
    rw [density] at step
    rw [d2] at pre
    omega
  have third : (shortCubic A B*J^2).natDegree<4*d := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow]
    omega
  have fourth : (3*X*D^2*H^2).natDegree<4*d := by
    refine natDegree_mul_le.trans_lt ?_
    have step := natDegree_mul_le (p:=(3*X:K[X])) (q:=D^2)
    have pre := natDegree_mul_le (p:=(3:K[X])) (q:=X)
    rw [density] at step
    rw [d3,natDegree_X] at pre
    rw [natDegree_pow]
    omega
  have fifth : (D*H^3).natDegree<4*d := by
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_pow]
    omega
  have sixth : (C (A-5*α)*D^3*H).natDegree<4*d := by
    refine natDegree_mul_le.trans_lt ?_
    have step := natDegree_C_mul_le (A-5*α) (D^3)
    rw [density] at step
    omega
  rw [expansion]
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ sixth)
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ fifth)
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ fourth)
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ third)
  exact (natDegree_add_le _ _).trans_lt (max_lt first second)

end EllipticVeluResidualDegree
set_option linter.hashCommand false in
#print axioms EllipticVeluResidualDegree.proper
