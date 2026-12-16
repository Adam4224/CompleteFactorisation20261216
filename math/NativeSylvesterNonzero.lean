module

public import NativeSylvesterGood
public import Mathlib.FieldTheory.Perfect

@[expose] public section

/-! Astra 6.2. The printed bad integer is nonzero on the actual irreducible
binary class of coefficient tapes. -/
noncomputable section
namespace NativeSylvesterNonzero

open NativeSylvester NativeInitializedField Polynomial Matrix
open scoped Classical BigOperators Matrix
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

private def vectorPoly {E : Type*} [Field E] {m : ℕ} (v : Fin (m+1) → E) : E[X] :=
  ∑ i : Fin (m+1), monomial i.val (v i)

private theorem vector_coeff {E : Type*} [Field E] {m : ℕ} (v : Fin (m+1) → E)
    (i : Fin (m+1)) : (vectorPoly v).coeff i.val = v i := by
  rw [vectorPoly, finsetSum_coeff]
  calc
    _ = (monomial i.val (v i)).coeff i.val := by
      apply Finset.sum_eq_single
      · intro j _ ne
        rw [coeff_monomial_apply, ite_eq_right (fun e => ne (Fin.ext e))]
      · simp
    _ = _ := coeff_monomial_same _ _

private theorem vector_degree {E : Type*} [Field E] {m : ℕ} (v : Fin (m+1) → E) :
    (vectorPoly v).natDegree ≤ m := by
  apply natDegree_le_iff_degree_le.mpr
  apply (degree_le_iff_coeff_zero _ _).mpr
  intro i hi
  have hi' : m < i := Nat.cast_lt.mp hi
  rw [vectorPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial_apply, ite_eq_right (fun e => by have := j.isLt; omega)]

private theorem polynomial_split {E : Type*} [Field E] (n : ℕ) (f : E[X])
    (v : Index n → E) :
    (∑ j : Index n, column n f j * C (v j)) =
      f * vectorPoly (fun j : Fin (n+1) => v ((splitIndex n).symm (.inl j))) +
      derivative f * vectorPoly (fun j : Fin (n+2) => v ((splitIndex n).symm (.inr j))) := by
  rw [show (∑ j : Index n, column n f j * C (v j)) =
      ∑ j : Fin (n+1) ⊕ Fin (n+2), column n f ((splitIndex n).symm j) * C (v ((splitIndex n).symm j)) by
    exact Fintype.sum_equiv (splitIndex n) _ _ (fun j => by rw [Equiv.symm_apply_apply])]
  rw [Fintype.sum_sum_type]
  simp only [column, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr,
    mul_assoc, mul_comm ((X:E[X])^_ ) (C _), C_mul_X_pow_eq_monomial, vectorPoly, Finset.mul_sum]

theorem det_ne_zero {E : Type*} [Field E] (n : ℕ) (f : E[X]) (df : f.natDegree = n+2)
    (separable : f.Separable) : (matrix n f).det ≠ 0 := by
  intro det
  obtain ⟨v,nz,vzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det
  let U := vectorPoly (fun j : Fin (n+1) => v ((splitIndex n).symm (.inl j)))
  let V := vectorPoly (fun j : Fin (n+2) => v ((splitIndex n).symm (.inr j)))
  have zero : (∑ j : Index n, column n f j * C (v j)) = 0 := by
    ext i
    rw [coeff_zero, finsetSum_coeff]
    simp only [coeff_mul_C]
    by_cases within : i < (n+1)+(n+2)
    · exact congrFun vzero ⟨i,within⟩
    · apply Finset.sum_eq_zero
      intro j _
      rw [coeff_eq_zero_of_natDegree_lt ((column_degree n f df.le j).trans_le (Nat.le_of_not_gt within)),zero_mul]
  rw [polynomial_split] at zero
  change f*U + derivative f*V = 0 at zero
  have dvd : f ∣ derivative f * V := by
    use -U
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_right zero
  have vz : V = 0 := eq_zero_of_dvd_of_natDegree_lt
    (separable.dvd_of_dvd_mul_left dvd) (by rw [df]; exact (vector_degree _).trans_lt (by omega))
  have uz : U = 0 := by
    rw [vz,mul_zero,add_zero] at zero
    exact (mul_eq_zero.mp zero).resolve_left separable.ne_zero
  apply nz
  ext j
  have he : v j = v ((splitIndex n).symm (splitIndex n j)) := by rw [Equiv.symm_apply_apply]
  rw [he]
  cases _hj : splitIndex n j with
  | inl i =>
    have h := vector_coeff (fun i : Fin (n+1) => v ((splitIndex n).symm (.inl i))) i
    change U.coeff i.val = _ at h
    rw [uz,coeff_zero] at h
    exact h.symm
  | inr i =>
    have h := vector_coeff (fun i : Fin (n+2) => v ((splitIndex n).symm (.inr i))) i
    change V.coeff i.val = _ at h
    rw [vz,coeff_zero] at h
    exact h.symm

theorem matrix_map {R E : Type*} [CommRing R] [CommRing E] (k : R →+* E)
    (n : ℕ) (f : R[X]) : (matrix n f).map k = matrix n (f.map k) := by
  ext i j
  simp only [Matrix.map_apply,matrix,column]
  cases _eq : splitIndex n j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, ← coeff_map, Polynomial.map_mul,
      Polynomial.map_pow, map_X, derivative_map]

theorem binary_det_ne_zero {N n : ℕ} (P : Proposal N n) :
    (((matrix n P.f).det : ℤ) : ZMod 2) ≠ 0 := by
  let cast := Int.castRingHom (ZMod 2)
  have map : P.f.map cast = FifthWindowCase.baseForm 2 P.base :=
    NativeSampledPolynomial.binary P.Q P.r P.base P.tape
  have binary : (P.f.map cast).Separable := by
    rw [map]
    exact PerfectField.separable_of_irreducible P.binary
  have dt : (P.f.map cast).natDegree = n+2 := by rw [map]; exact P.binaryDegree
  change cast (matrix n P.f).det ≠ 0
  rw [RingHom.map_det]
  change ((matrix n P.f).map cast).det ≠ 0
  rw [matrix_map]
  exact det_ne_zero n _ dt binary

theorem bad_ne_zero {N n : ℕ} (P : Proposal N n) {content : ℤ} (hc : content ≠ 0) :
    bad n P.f content ≠ 0 := by
  rw [bad_resultant n P.f P.degree]
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) hc) ?_
  intro z
  exact binary_det_ne_zero P (by rw [z, Int.cast_zero])

theorem bad_natAbs_pos {N n : ℕ} (P : Proposal N n) {content : ℤ} (hc : content ≠ 0) :
    0 < (bad n P.f content).natAbs :=
  Int.natAbs_pos.mpr (bad_ne_zero P hc)

end NativeSylvesterNonzero
