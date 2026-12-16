module

public import SparseProjectionCoins
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! Astra 6.2. The finite Krylov vectors for the printed iterate and
the polynomial used to recover the marked zero component. -/
noncomputable section
namespace SparseMarkedKrylov
open Finset Polynomial SparseDiagonalModel SparseProjectionCoins
open scoped Classical Polynomial Matrix BigOperators

variable {F : Type*} [Field F]
variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

def polyVector (T : Matrix R R F) (p : F[X]) (v : R → F) : R → F :=
  (aeval T p).mulVec v

def krylov (T : Matrix R R F) (v : R → F) (j : ℕ) : R → F :=
  (T^j).mulVec v

theorem aevalVec_monomial (T : Matrix R R F) (v : R → F) (j : ℕ) (a : F) :
    polyVector T (monomial j a) v = a • krylov T v j := by
  rw [polyVector,krylov,aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
    Matrix.smul_mulVec]

theorem sum_vec (T : Matrix R R F) (v : R→F) {ι : Type*}
    (S : Finset ι) (p : ι → F[X]) :
    polyVector T (∑ i∈S,p i) v = ∑ i∈S,polyVector T (p i) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [polyVector]
  | @insert i s notin ih =>
    simp only [sum_insert notin,polyVector,map_add,Matrix.add_mulVec]
    simp only [polyVector] at ih
    rw [ih]

structure Shortest (T : Matrix R R F) (v : R→F) (p : F[X]) : Prop where
  monic : p.Monic
  kills : polyVector T p v=0
  least : ∀ q : F[X],q.Monic → polyVector T q v=0 → p.natDegree≤q.natDegree

theorem exists_shortest (T : Matrix R R F) (v : R→F) :
    ∃ p : F[X],Shortest T v p ∧ p.natDegree≤Fintype.card R := by
  let P (m : ℕ) := ∃ q : F[X],q.Monic ∧ polyVector T q v=0 ∧ q.natDegree=m
  have ex : ∃ m,P m := ⟨T.charpoly.natDegree,T.charpoly,T.charpoly_monic,
    by simp only [polyVector,Matrix.aeval_self_charpoly,Matrix.zero_mulVec],rfl⟩
  obtain ⟨p,monic,kills,deg⟩ := Nat.find_spec ex
  refine ⟨p,⟨monic,kills,fun q mo ki=>deg.symm ▸ Nat.find_min' ex ⟨q,mo,ki,rfl⟩⟩,?_⟩
  rw [deg,←Matrix.charpoly_natDegree_eq_dim T]
  exact Nat.find_min' ex ⟨T.charpoly,T.charpoly_monic,
    by simp only [polyVector,Matrix.aeval_self_charpoly,Matrix.zero_mulVec],rfl⟩

theorem least_nonzero {T : Matrix R R F} {v : R→F} {p : F[X]} (hp : Shortest T v p)
    {q : F[X]} (nz : q≠0) (kill : polyVector T q v=0) :
    p.natDegree≤q.natDegree := by
  let q₀ := q * Polynomial.C q.leadingCoeff⁻¹
  have mo : q₀.Monic := monic_mul_leadingCoeff_inv nz
  have deg : q₀.natDegree=q.natDegree := by
    dsimp only [q₀]
    rw [natDegree_mul nz (by simp [leadingCoeff_ne_zero.mpr nz]),natDegree_C,add_zero]
  refine (hp.least q₀ mo ?_).trans_eq deg
  dsimp only [q₀]
  rw [mul_comm,polyVector,map_mul,aeval_C,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,Matrix.smul_mulVec]
  change q.leadingCoeff⁻¹ • polyVector T q v=0
  rw [kill,smul_zero]

theorem independent {T : Matrix R R F} {v : R→F} {p : F[X]} (hp : Shortest T v p) :
    LinearIndependent F (fun j : Fin p.natDegree=>krylov T v j) := by
  rw [Fintype.linearIndependent_iff]
  intro g zero j
  let q : F[X] := ∑ i : Fin p.natDegree,monomial i.val (g i)
  have coeff : q.coeff j.val=g j := by
    simp only [q,Polynomial.finsetSum_coeff,coeff_monomial_apply]
    rw [sum_eq_single j]
    · simp
    · intro i _ h
      simp [show i.val≠j.val from fun e=>h (Fin.ext e)]
    · simp
  by_contra nz
  have qnz : q≠0 := fun e=>nz (by simpa [e] using coeff.symm)
  have kill : polyVector T q v=0 := by
    dsimp only [q]
    rw [sum_vec]
    simp_rw [aevalVec_monomial]
    exact zero
  have deg : q.natDegree≤p.natDegree-1 :=
    natDegree_sum_le_of_forall_le _ _ (fun i _=>
      (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt i.isLt))
  have bounds := least_nonzero hp qnz kill
  have index := j.isLt
  omega

theorem projection_eval {A : Matrix R C F} {T : Matrix R R F} (M : Model A T)
    (v : R→F) (p : F[X]) :
    M.proj (polyVector T p v) = p.coeff 0 • M.proj v := by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    simp only [polyVector,map_add,Matrix.add_mulVec,coeff_add,add_smul] at *
    rw [ip,iq]
  | monomial j a =>
    rw [aevalVec_monomial,map_smul,coeff_monomial_apply]
    cases j with
    | zero => simp [krylov,Matrix.one_mulVec]
    | succ j =>
      simp only [Nat.succ_ne_zero,if_false,zero_smul,krylov,pow_succ',←Matrix.mulVec_mulVec,M.kills,smul_zero]

theorem marked_solution {A : Matrix R C F} {T : Matrix R R F} (M : Model A T)
    {v : R→F} {p : F[X]} (short : Shortest T v p) (i : R) (seen : M.proj v i≠0) :
    ∃ q : F[X],p=Polynomial.X*q ∧ q.coeff 0≠0 ∧
      A.transpose.mulVec (polyVector T q v)=0 ∧ polyVector T q v i≠0 := by
  have z := projection_eval M v p
  rw [short.kills,map_zero] at z
  have pc : p.coeff 0=0 := by
    have hz := congrFun z i
    exact (mul_eq_zero.mp hz.symm).resolve_right seen
  obtain ⟨q,eq⟩ := X_dvd_iff.mpr pc
  have nk : T.mulVec (polyVector T q v)=0 := by
    have h := short.kills
    rw [eq,polyVector,map_mul,aeval_X,←Matrix.mulVec_mulVec] at h
    exact h
  have ker := (M.zero_iff _).mp nk
  have fixed := (M.fixes _ ker).symm.trans (projection_eval M v q)
  have qnz : q≠0 := fun e=>short.monic.ne_zero (by simp [eq,e])
  have qmonic : q.Monic := by
    have h := short.monic
    rw [eq,Monic,leadingCoeff_monic_mul monic_X] at h
    exact h
  have qdegree : q.natDegree<p.natDegree := by
    rw [eq,natDegree_mul X_ne_zero qnz,natDegree_X]
    omega
  have qc : q.coeff 0≠0 := by
    intro c
    have kill : polyVector T q v=0 := by rw [fixed,c,zero_smul]
    exact (not_le_of_gt qdegree) (short.least _ qmonic kill)
  refine ⟨q,eq,qc,ker,?_⟩
  rw [fixed]
  exact mul_ne_zero qc seen

end SparseMarkedKrylov
#print axioms SparseMarkedKrylov.exists_shortest
#print axioms SparseMarkedKrylov.independent
#print axioms SparseMarkedKrylov.marked_solution
