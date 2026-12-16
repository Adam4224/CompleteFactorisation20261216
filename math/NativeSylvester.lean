module

public import NativeProbeBadPlaces
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

/-! Astra 6.2. The literal primitive-polynomial bad integer from the
coefficient Sylvester matrix. Normalize its highest coefficient row by
construction, so division by the leading coefficient is unnecessary. -/
noncomputable section
namespace NativeSylvester

open Polynomial Matrix
open scoped Classical BigOperators Matrix
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

abbrev Index (n : ℕ) := Fin ((n+1)+(n+2))

def splitIndex (n : ℕ) : Index n ≃ (Fin (n+1) ⊕ Fin (n+2)) :=
  finSumFinEquiv.symm

def column {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) (j : Index n) : R[X] :=
  (splitIndex n j).elim (fun i => f*X^i.val) (fun i => derivative f*X^i.val)

def matrix {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) : Matrix (Index n) (Index n) R :=
  fun i j => (column n f j).coeff i.val

def top (n : ℕ) : Index n := ⟨(n+1)+(n+1), by omega⟩

def topNormalized (n : ℕ) (j : Index n) : ℤ :=
  (splitIndex n j).elim (fun i => if i.val=n then 1 else 0)
    (fun i => if i.val=n+1 then (n+2:ℕ) else 0)

def normalized (n : ℕ) (f : ℤ[X]) : Matrix (Index n) (Index n) ℤ :=
  (matrix n f).updateRow (top n) (topNormalized n)

def discriminant (n : ℕ) (f : ℤ[X]) : ℤ :=
  (-1)^((n+2)*(n+1)/2) * (normalized n f).det

def bad (n : ℕ) (f : ℤ[X]) (content : ℤ) : ℤ :=
  content * f.leadingCoeff * discriminant n f

theorem column_degree {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (f : R[X])
    (bound : f.natDegree ≤ n+2) (j : Index n) :
    (column n f j).natDegree < (n+1)+(n+2) := by
  unfold column
  cases _e : splitIndex n j with
  | inl i =>
    dsimp only [Sum.elim_inl]
    have le := (natDegree_mul_le (p:=f) (q:=(X:R[X])^i.val))
    rw [natDegree_X_pow] at le
    have _ir := i.isLt
    omega
  | inr i =>
    dsimp only [Sum.elim_inr]
    have le := (natDegree_mul_le (p:=derivative f) (q:=(X:R[X])^i.val))
    rw [natDegree_X_pow] at le
    have deriv := natDegree_derivative_le f
    have _ir := i.isLt
    omega

theorem top_coeff (n : ℕ) (f : ℤ[X]) (df : f.natDegree = n+2) (j : Index n) :
    matrix n f (top n) j = f.leadingCoeff * topNormalized n j := by
  unfold matrix column topNormalized
  cases _e : splitIndex n j with
  | inl i =>
    dsimp only [Sum.elim_inl,top]
    have sh : i.val ≤ (n+1)+(n+1) := by have := i.isLt; omega
    rw [coeff_mul_X_pow', if_pos sh]
    by_cases last : i.val=n
    · rw [if_pos last, last, show (n+1+(n+1))-n = n+2 by omega, ← df]
      rw [leadingCoeff,mul_one]
    · rw [if_neg last, mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by have := i.isLt; omega)
  | inr i =>
    dsimp only [Sum.elim_inr,top]
    have sh : i.val ≤ (n+1)+(n+1) := by have := i.isLt; omega
    rw [coeff_mul_X_pow', if_pos sh, coeff_derivative]
    by_cases last : i.val=n+1
    · rw [if_pos last, last, show (n+1+(n+1))-(n+1)+1 = n+2 by omega]
      nth_rw 1 [← df]
      rw [leadingCoeff]
      rw [show (n+1+(n+1))-(n+1)=n+1 by omega]
      push_cast
      ring
    · rw [if_neg last, mul_zero, coeff_eq_zero_of_natDegree_lt (by have := i.isLt; omega), zero_mul]

theorem resultant_normalized (n : ℕ) (f : ℤ[X]) (df : f.natDegree = n+2) :
    (matrix n f).det = f.leadingCoeff * (normalized n f).det := by
  have recover : matrix n f = (normalized n f).updateRow (top n) (f.leadingCoeff • normalized n f (top n)) := by
    ext i j
    by_cases h : i=top n
    · subst i
      rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, normalized, Matrix.updateRow_self]
      exact top_coeff n f df j
    · rw [Matrix.updateRow_ne h,normalized,Matrix.updateRow_ne h]
  rw [recover, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

theorem bad_resultant (n : ℕ) (f : ℤ[X]) (df : f.natDegree = n+2) (content : ℤ) :
    bad n f content = (-1)^((n+2)*(n+1)/2) * content * (matrix n f).det := by
  rw [resultant_normalized n f df]
  unfold bad discriminant
  ring

theorem root_resultant {E : Type*} [Field E] (n : ℕ) (f : ℤ[X]) (df : f.natDegree ≤ n+2)
    (s : E) (one : aeval s f = 0) (two : aeval s (derivative f) = 0) :
    ((matrix n f).det : E) = 0 := by
  let M := (matrix n f).map (Int.castRingHom E)
  let v : Index n → E := fun i => s^i.val
  have vanish : v ᵥ* M = 0 := by
    ext j
    change (∑ i : Index n, s^i.val * (Int.castRingHom E) ((column n f j).coeff i.val)) = 0
    simp_rw [mul_comm (s^_)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (Int.castRingHom E) ((column n f j).coeff i) * s^i),
      ← eval₂_eq_sum_range' _ (column_degree n f df j)]
    change aeval s (column n f j) = 0
    unfold column
    cases _e : splitIndex n j <;> simp only [Sum.elim_inl,Sum.elim_inr,_root_.map_mul,one,two,zero_mul]
  by_contra h
  have det : M.det ≠ 0 := by
    change ((matrix n f).map (Int.castRingHom E)).det ≠ 0
    change (Int.castRingHom E) (matrix n f).det ≠ 0 at h
    simpa only [RingHom.map_det] using! h
  have vec := Matrix.eq_zero_of_vecMul_eq_zero det vanish
  have e := congrFun vec (⟨0,by omega⟩ : Index n)
  change s^0 = 0 at e
  exact one_ne_zero (by simpa only [pow_zero] using e)

end NativeSylvester
