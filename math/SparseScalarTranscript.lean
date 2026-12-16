module

public import SparseHankel
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-! Astra 6.2. Read forward recurrences as coefficients of the reversed
finite transcript, using only polynomials of explicitly bounded degree. -/
noncomputable section
namespace SparseScalarTranscript
open Finset Polynomial SparseMarkedKrylov SparseHankel
open scoped Classical Polynomial Matrix BigOperators

variable {F : Type*} [Field F]
variable {R : Type*} [Fintype R] [DecidableEq R]

theorem recurrence (T : Matrix R R F) (v u : R→F) (p : F[X])
    (kill : polyVector T p v=0) (i : ℕ) :
    ∑ j∈range (p.natDegree+1),p.coeff j * sequence T v u (i+j)=0 := by
  have r := (as_sum_range p)
  conv_lhs at kill => rw [r]
  rw [sum_vec] at kill
  simp_rw [aevalVec_monomial] at kill
  have mul := congrArg (T^i).mulVecLin kill
  simp only [map_sum,map_smul,Matrix.mulVecLin_apply,Matrix.mulVec_zero,krylov,
    Matrix.mulVec_mulVec,←pow_add] at mul
  let l : (R→F) →ₗ[F] F :=
    { toFun := fun x=>∑ r:R,u r*x r
      map_add' := by intro x y; simp only [Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        apply sum_congr rfl
        intro k _
        ring }
  have test := congrArg l mul
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at test
  exact test

def reversed (m : ℕ) (s : ℕ→F) : F[X] :=
  ∑ i∈range (2*m),monomial i (s (2*m-1-i))

theorem coeff_reversed (m : ℕ) (s : ℕ→F) {i : ℕ} (hi : i<2*m) :
    (reversed m s).coeff i=s (2*m-1-i) := by
  simp only [reversed,finsetSum_coeff,coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro j _ neq
    exact Finsupp.single_eq_of_ne' neq
  · intro notin
    exact (notin (mem_range.mpr hi)).elim

theorem degree_reversed (m : ℕ) (pos : 0<m) (s : ℕ→F) :
    (reversed m s).natDegree<2*m := by
  have h : (reversed m s).natDegree≤2*m-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun i hi=>
      (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (mem_range.mp hi)))
  omega

theorem coefficient (m : ℕ) (s : ℕ→F) (p : F[X]) {a : ℕ}
    (an : a<2*m) (depth : p.natDegree≤a) :
    (p*reversed m s).coeff a =
      ∑ j∈range (p.natDegree+1),p.coeff j*s ((2*m-1-a)+j) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun x=>p.coeff x.1*(reversed m s).coeff x.2) a]
  have erase : range (p.natDegree+1) ⊆ range (a+1) :=
    range_mono (Nat.succ_le_succ depth)
  rw [←sum_subset erase (by
    intro j _ hj
    rw [coeff_eq_zero_of_natDegree_lt (by simpa only [mem_range,not_lt,Nat.succ_le_iff] using hj),zero_mul])]
  apply sum_congr rfl
  intro j hj
  have ja : j≤a := (Nat.le_of_lt_succ (mem_range.mp hj)).trans depth
  rw [coeff_reversed m s (by omega)]
  congr 2
  omega

theorem remainder (T : Matrix R R F) (v u : R→F) (p : F[X])
    (kill : polyVector T p v=0) (m : ℕ) (pos : 0<m) (limit : p.natDegree≤m) :
    ∃ a b : F[X],p*reversed m (sequence T v u) = a*X^(2*m)+b ∧ b.natDegree<m := by
  let W : F[X] := X^(2*m)
  let P := p*reversed m (sequence T v u)
  let a := P /ₘ W
  let b := P %ₘ W
  have mw : W.Monic := monic_X_pow _
  have decomp : P=a*W+b := by
    simpa only [P,a,b,add_comm,mul_comm] using (modByMonic_add_div P W).symm
  refine ⟨a,b,decomp,?_⟩
  have small : b.natDegree≤m-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases inside : j<2*m
    · have jlo : m≤j := by omega
      have zero := X_pow_dvd_iff.mp (show W∣a*W by exact dvd_mul_left _ _)
      have equal := congrArg (fun p : F[X]=>p.coeff j) decomp
      simp only [coeff_add,zero j inside,zero_add] at equal
      rw [←equal]
      exact (coefficient m _ p inside (limit.trans jlo)).trans (recurrence T v u p kill _)
    · have wd : W≠1 := by
        intro eq
        have dd := congrArg natDegree eq
        dsimp only [W] at dd
        rw [natDegree_X_pow,natDegree_one] at dd
        omega
      have d : b.natDegree<2*m := by
        simpa only [W,natDegree_X_pow] using natDegree_modByMonic_lt P mw wd
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  omega

end SparseScalarTranscript
#print axioms SparseScalarTranscript.remainder
