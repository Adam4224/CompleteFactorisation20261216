module

public import SparseForwardRecovery
public import Mathlib.Data.List.Range

@[expose] public section

/-! Astra 6.2. Decode the first marked binary basis coordinate of the
actual recovered marked extension vector and verify it on the original
matrix before returning it. -/
noncomputable section
namespace SparseBinaryKrylov
open Finset Polynomial SparseDiagonalModel SparseDiagonalGram SparseMarkedKrylov
open SparseHankel SparseForwardRecovery RetainedPivotMarkCore
open Module (Basis)
open scoped Classical Polynomial Matrix BigOperators

universe u
variable {F : Type u} [Field F] [Algebra (ZMod 2) F]
variable {R C : Type u} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

private theorem binary_one {a : ZMod 2} (nz : a≠0) : a=1 := by
  have bound := ZMod.val_lt a
  have nzero : a.val≠0 := fun e=>nz (ZMod.val_injective 2 (by simpa using e))
  exact ZMod.val_injective 2 (by rw [ZMod.val_one_eq_one_mod]; omega)

def coordinate {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (j : Fin k) (z : R→F) : R→ZMod 2 :=
  fun r=>b.repr (z r) j

theorem coordinate_kernel (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    {z : R→F} (hz : (A.map (algebraMap (ZMod 2) F)).transpose.mulVec z=0) (j : Fin k) :
    A.transpose.mulVec (coordinate b j z)=0 := by
  ext c
  have h := congrFun hz c
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.map_apply,Pi.zero_apply,
    ←Algebra.smul_def] at h
  have e := congrArg (b.coord j) h
  simpa only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,coordinate,Pi.zero_apply,
    map_sum,map_smul,map_zero,Basis.coord_apply,smul_eq_mul] using e

def first {ι : Type*} (p : ι→Bool) : List ι→Option ι
  | [] => none
  | x::xs => if p x then some x else first p xs

private theorem first_exists {ι : Type*} (p : ι→Bool) (l : List ι)
    (hit : ∃ j∈l,p j=true) :
    ∃ j,first p l=some j ∧ p j=true := by
  induction l with
  | nil => simp at hit
  | cons a l ih =>
    by_cases head : p a=true
    · exact ⟨a,by simp only [first,if_pos head],head⟩
    · obtain ⟨j,mem,test⟩ := hit
      rcases List.mem_cons.mp mem with eq|belongs
      · exact (head (eq ▸ test)).elim
      · obtain ⟨q,found,witness⟩ := ih ⟨j,belongs,test⟩
        exact ⟨q,by simp only [first,if_neg head,found],witness⟩

def firstMark {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R) (z : R→F) : Option (Fin k) :=
  first (fun j=>decide (coordinate b j z i=1)) (List.finRange k)

theorem firstMark_exists {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R) (z : R→F)
    (marked : z i≠0) :
    ∃ j,firstMark b i z=some j ∧ coordinate b j z i=1 := by
  have existsKo : ∃ j,coordinate b j z i=1 := by
    by_contra no
    push_neg at no
    have facts (j : Fin k) : coordinate b j z i=0 := by
      by_contra nz
      exact no j (binary_one nz)
    have zr : b.repr (z i)=0 := Finsupp.ext (fun j=>facts j)
    exact marked (b.repr.injective (zr.trans (map_zero b.repr).symm))
  obtain ⟨j,j1⟩ := existsKo
  obtain ⟨q,h,nz⟩ := first_exists (fun j=>decide (coordinate b j z i=1)) (List.finRange k)
    ⟨j,List.mem_finRange _,decide_eq_true j1⟩
  exact ⟨q,h,of_decide_eq_true nz⟩

def verify (A : Matrix R C (ZMod 2)) (i : R) (g : R→ZMod 2) : Option (R→ZMod 2) :=
  if g i=1 ∧ A.transpose.mulVec g=0 then some g else none

theorem verify_sound (A : Matrix R C (ZMod 2)) (i : R) {g x : R→ZMod 2}
    (success : verify A i g=some x) :
    x i=1 ∧ A.transpose.mulVec x=0 := by
  unfold verify at success
  split at success
  · have eq := Option.some.inj success
    subst x
    assumption
  · contradiction

def checkedVector (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    (i : R) (z : R→F) : Option (R→ZMod 2) :=
  if (A.map (algebraMap (ZMod 2) F)).transpose.mulVec z=0 ∧ z i≠0 then
    (firstMark b i z).bind (fun j=>verify A i (coordinate b j z))
  else none

theorem checkedVector_sound (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    (i : R) (z : R→F) (x : R→ZMod 2) (hit : checkedVector A b i z=some x) :
    x i=1 ∧ A.transpose.mulVec x=0 := by
  unfold checkedVector at hit
  split at hit
  · cases e : firstMark b i z with
    | none => simp only [e,Option.bind_none] at hit; contradiction
    | some j =>
      simp only [e,Option.bind_some] at hit
      exact verify_sound A i hit
  · contradiction

theorem checkedVector_complete (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    (i : R) (z : R→F) (ker : (A.map (algebraMap (ZMod 2) F)).transpose.mulVec z=0)
    (marked : z i≠0) : ∃ x,checkedVector A b i z=some x := by
  obtain ⟨j,firstGood,thisOne⟩ := firstMark_exists b i z marked
  refine ⟨coordinate b j z,?_⟩
  rw [checkedVector,if_pos ⟨ker,marked⟩,firstGood]
  change verify A i (coordinate b j z)=some (coordinate b j z)
  rw [verify,if_pos ⟨thisOne,coordinate_kernel A b ker j⟩]

def trial (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    (i : R) (d : R→F) (e : C→F) (v u : R→F) : Option (R→ZMod 2) := by
  classical
  let T := runMatrix (A.map (algebraMap (ZMod 2) F)) d e
  exact (recover (Fintype.card R) (sequence T v u)).bind (fun p=>
    let q := p /ₘ X
    if p=X*q ∧ q.coeff 0≠0 then checkedVector A b i (polyVector T q v)
    else none)

theorem trial_sound (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    (i : R) (d : R→F) (e : C→F) (v u : R→F) (x : R→ZMod 2)
    (hit : trial A b i d e v u=some x) :
    x i=1 ∧ A.transpose.mulVec x=0 := by
  let T := runMatrix (A.map (algebraMap (ZMod 2) F)) d e
  cases h : recover (Fintype.card R) (sequence T v u) with
  | none =>
    simp only [T] at h
    simp [trial,h,Option.bind] at hit
  | some p =>
    simp only [T] at h
    simp only [trial,h,Option.bind] at hit
    split at hit
    · exact checkedVector_sound A b i _ x hit
    · contradiction

theorem trial_complete (A : Matrix R C (ZMod 2)) {k : ℕ} (b : Basis (Fin k) (ZMod 2) F)
    (i : R) (d : R→F) (e : C→F) (v u : R→F)
    (M : Model (A.map (algebraMap (ZMod 2) F)) (runMatrix (A.map (algebraMap (ZMod 2) F)) d e))
    (seen : M.proj v i≠0) {p : F[X]}
    (short : Shortest (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) v p)
    (cap : p.natDegree≤Fintype.card R)
    (hank : (hankel (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) v p.natDegree u).det≠0) :
    ∃ x,trial A b i d e v u=some x := by
  let T := runMatrix (A.map (algebraMap (ZMod 2) F)) d e
  have positive : 0<Fintype.card R := Fintype.card_pos_iff.mpr ⟨i⟩
  obtain ⟨q,eq,unit,ker,mark⟩ := marked_solution M short i seen
  have polynomial : p /ₘ X=q := by
    rw [eq]
    exact mul_divByMonic_cancel_left q monic_X
  obtain ⟨x,w⟩ := checkedVector_complete A b i (polyVector T q v) ker mark
  refine ⟨x,?_⟩
  have returned := exact_recovery T v u short _ positive cap hank
  simp only [T] at returned w
  simp only [trial,returned,Option.bind]
  rw [polynomial,if_pos ⟨eq,unit⟩]
  exact w

private theorem first_as_find {ι : Type*} (p : ι→Bool) (l : List ι) :
    first p l=l.find? p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [first,List.find?_cons,ih]
    cases p x <;> rfl

theorem firstMark_as_find {k : ℕ} (b : Basis (Fin k) (ZMod 2) F) (i : R) (z : R→F) :
    firstMark b i z=(List.finRange k).find? (fun j=>decide (coordinate b j z i=1)) := by
  exact first_as_find _ _
end SparseBinaryKrylov
#print axioms SparseBinaryKrylov.trial_sound
#print axioms SparseBinaryKrylov.trial_complete
