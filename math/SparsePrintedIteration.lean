module

public import SparseBinaryKrylov
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-! Astra 6.2. The actual sparse Krylov pass walks the nonzero row and
column lists. Its finite transcript, Horner-style vector evaluation,
and returned marked dependency coincide with the checked dense model. -/
noncomputable section
namespace SparsePrintedIteration
open Finset Polynomial SparseDiagonalGram SparseMarkedKrylov SparseHankel
open SparseBinaryKrylov SparseForwardRecovery SparseScalarTranscript
open Module (Basis)
open scoped Classical Polynomial Matrix BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

universe u v
variable {R C F : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
  [Field F] [Algebra (ZMod 2) F]

/-- Materialize each pass before it is read by the next pass. -/
def buffer {J : Type u} {n : ℕ} {V : Type v} (order : J ≃ Fin n) (f : J→V) : J→V :=
  let data := Array.ofFn (fun j=>f (order.symm j))
  fun j=>data[(order j).val]'(by simpa only [data,Array.size_ofFn] using (order j).isLt)

@[simp] theorem buffer_eq {J : Type u} {n : ℕ} {V : Type v} (order : J ≃ Fin n) (f : J→V) :
    buffer order f=f := by
  funext j
  simp [buffer]

structure Pattern (A : Matrix R C (ZMod 2)) where
  rowOrder : R ≃ Fin (Fintype.card R)
  colOrder : C ≃ Fin (Fintype.card C)
  row : R → List C
  col : C → List R
  rowDistinct : ∀ i,(row i).Nodup
  colDistinct : ∀ j,(col j).Nodup
  rowSupport : ∀ i j,j ∈ row i ↔ A i j=1
  colSupport : ∀ i j,i ∈ col j ↔ A i j=1

def ofMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) : Pattern A where
  rowOrder := finCongr (Fintype.card_fin m).symm
  colOrder := finCongr (Fintype.card_fin n).symm
  row := buffer (Equiv.refl _) (fun i=>(List.finRange n).filter (fun j=>decide (A i j=1)))
  col := buffer (Equiv.refl _) (fun j=>(List.finRange m).filter (fun i=>decide (A i j=1)))
  rowDistinct i := by simpa only [buffer_eq] using (List.nodup_finRange n).filter (fun j=>decide (A i j=1))
  colDistinct j := by simpa only [buffer_eq] using (List.nodup_finRange m).filter (fun i=>decide (A i j=1))
  rowSupport i j := by simp only [buffer_eq,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  colSupport i j := by simp only [buffer_eq,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

private theorem bit_zero {a : ZMod 2} (notOne : a≠1) : a=0 := by
  have bound := ZMod.val_lt a
  have no : a.val≠1 := fun h=>notOne (ZMod.val_injective 2 (by
    rw [ZMod.val_one_eq_one_mod]
    exact h))
  exact ZMod.val_injective 2 (by simpa using (show a.val=0 by omega))

private theorem dot_support {J : Type} [Fintype J] [DecidableEq J]
    (a : J→ZMod 2) (xs : List J) (nodup : xs.Nodup) (support : ∀ j,j∈xs ↔ a j=1)
    (v : J→F) :
    (xs.map v).sum = ∑ j : J,algebraMap (ZMod 2) F (a j)*v j := by
  rw [←List.sum_toFinset _ nodup]
  calc
    _ = ∑ j∈xs.toFinset,algebraMap (ZMod 2) F (a j)*v j := by
      apply sum_congr rfl
      intro j hj
      rw [(support j).mp (List.mem_toFinset.mp hj),map_one,one_mul]
    _ = _ := by
      apply Fintype.sum_subset
      intro j hz
      by_contra notIn
      have a0 : a j=0 := bit_zero (fun h=>notIn (List.mem_toFinset.mpr ((support j).mpr h)))
      exact hz (by rw [a0,map_zero,zero_mul])

namespace Pattern
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)

def forward (v : C→F) : R→F := fun i=>(P.row i |>.map v).sum

def backward (v : R→F) : C→F := fun j=>(P.col j |>.map v).sum

theorem forward_eq (v : C→F) :
    P.forward v=(A.map (algebraMap (ZMod 2) F)).mulVec v := by
  ext i
  exact dot_support (A i) _ (P.rowDistinct i) (P.rowSupport i) v

theorem backward_eq (v : R→F) :
    P.backward v=(A.map (algebraMap (ZMod 2) F)).transpose.mulVec v := by
  ext j
  exact dot_support (fun i=>A i j) _ (P.colDistinct j) (fun i=>P.colSupport i j) v

def advance (d : R→F) (e : C→F) (v : R→F) : R→F :=
  let b := buffer P.colOrder (P.backward v)
  let w := buffer P.colOrder (fun j=>e j*b j)
  let a := buffer P.rowOrder (P.forward w)
  buffer P.rowOrder (fun i=>d i*a i)

theorem advance_eq (d : R→F) (e : C→F) (v : R→F) :
    P.advance d e v = (runMatrix (A.map (algebraMap (ZMod 2) F)) d e).mulVec v := by
  have lower : (fun j=>e j*P.backward v j) = (Matrix.diagonal e).mulVec (P.backward v) := by
    ext j
    exact (Matrix.mulVec_diagonal e _ j).symm
  simp only [advance,buffer_eq]
  rw [lower,forward_eq,backward_eq]
  ext i
  rw [runMatrix,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.mulVec_diagonal]

def observe (d : R→F) (e : C→F) (u : R→F) : ℕ → (R→F) → List F
  | 0, _ => []
  | n+1,v => (∑ r:R,u r*v r)::observe d e u n (P.advance d e v)

theorem observe_eq (d : R→F) (e : C→F) (u : R→F) (n : ℕ) (v : R→F)
    (i : ℕ) (inside : i<n) :
    (P.observe d e u n v).getD i 0 =
      sequence (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) v u i := by
  induction n generalizing v i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [observe,List.getD,SparseHankel.sequence,krylov,Matrix.one_mulVec]
    | succ i =>
      simp only [observe,List.getD_cons_succ]
      rw [ih _ _ (by omega),advance_eq]
      simp only [SparseHankel.sequence,krylov,Matrix.mulVec_mulVec,pow_succ]

def combine (d : R→F) (e : C→F) (p : F[X]) : ℕ → ℕ → (R→F) → R→F
  | 0,_,_ => 0
  | n+1,i,v => buffer P.rowOrder (p.coeff i • v+combine d e p n (i+1) (P.advance d e v))

theorem combine_eq (d : R→F) (e : C→F) (p : F[X]) (n i : ℕ) (v : R→F) :
    let T := runMatrix (A.map (algebraMap (ZMod 2) F)) d e
    P.combine d e p n i (krylov T v i) =
      ∑ j∈range n,p.coeff (i+j) • krylov T v (i+j) := by
  let T := runMatrix (A.map (algebraMap (ZMod 2) F)) d e
  change P.combine d e p n i (krylov T v i) = ∑ j∈range n,p.coeff (i+j) • krylov T v (i+j)
  induction n generalizing i with
  | zero => simp [combine]
  | succ n ih =>
    have next : P.advance d e (krylov T v i)=krylov T v (i+1) := by
      rw [advance_eq]
      change T.mulVec ((T^i).mulVec v)= _
      rw [Matrix.mulVec_mulVec,krylov,pow_succ']
    rw [combine,buffer_eq,next,ih,sum_range_succ']
    have shift (j : ℕ) : i+1+j=i+(j+1) := by omega
    simp only [add_zero,shift,add_comm]

def evaluate (d : R→F) (e : C→F) (p : F[X]) (v : R→F) : R→F :=
  P.combine d e p (p.natDegree+1) 0 v

theorem evaluate_eq (d : R→F) (e : C→F) (p : F[X]) (v : R→F) :
    P.evaluate d e p v=polyVector (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) p v := by
  unfold evaluate
  have init : krylov (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) v 0 = v := by
    simp [krylov, Matrix.one_mulVec]
  have h := P.combine_eq d e p (p.natDegree+1) 0 v
  dsimp only at h
  rw [init] at h
  rw [h]
  conv_rhs => rw [as_sum_range p]
  rw [sum_vec]
  simp only [zero_add, aevalVec_monomial]

theorem recovered_eq (d : R→F) (e : C→F) (v u : R→F) (m : ℕ) :
    recover m (fun i=> (P.observe d e u (2*m) v).getD i 0) =
      recover m (sequence (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) v u) := by
  have polys : reversed m (fun i=>(P.observe d e u (2*m) v).getD i 0) =
      reversed m (sequence (runMatrix (A.map (algebraMap (ZMod 2) F)) d e) v u) := by
    unfold reversed
    apply sum_congr rfl
    intro i hi
    exact congrArg (monomial i) (P.observe_eq d e u (2*m) v _ (by have b := mem_range.mp hi; omega))
  rw [recover, recover,polys]

def checkedSparse {k : ℕ} (basis : Basis (Fin k) (ZMod 2) F) (i : R) (z : R→F) : Option (R→ZMod 2) := by
  classical
  exact if P.backward z=0 ∧ z i≠0 then
    (firstMark basis i z).bind (fun j=>
      let x := coordinate basis j z
      if x i=1 ∧ P.backward (F:=ZMod 2) x=0 then some x else none)
  else none

theorem checkedSparse_eq {k : ℕ} (basis : Basis (Fin k) (ZMod 2) F) (i : R) (z : R→F) :
    P.checkedSparse basis i z = checkedVector A basis i z := by
  have self : A.map (algebraMap (ZMod 2) (ZMod 2))=A := by
    ext r c
    rfl
  unfold checkedSparse checkedVector verify
  simp only [P.backward_eq,self]

def trialSparse {k : ℕ} (basis : Basis (Fin k) (ZMod 2) F) (i : R)
    (d : R→F) (e : C→F) (v u : R→F) : Option (R→ZMod 2) := by
  classical
  let m := Fintype.card R
  let d := buffer P.rowOrder d
  let e := buffer P.colOrder e
  let v := buffer P.rowOrder v
  let u := buffer P.rowOrder u
  let reads := P.observe d e u (2*m) v
  exact (recover m (fun j=>reads.getD j 0)).bind (fun p=>
    let q := p /ₘ X
    if p=X*q ∧ q.coeff 0≠0 then P.checkedSparse basis i (P.evaluate d e q v)
    else none)

theorem trial_eq {k : ℕ} (basis : Basis (Fin k) (ZMod 2) F) (i : R)
    (d : R→F) (e : C→F) (v u : R→F) :
    P.trialSparse basis i d e v u=trial A basis i d e v u := by
  simp only [trialSparse,buffer_eq,trial,recovered_eq,evaluate_eq,checkedSparse_eq]

end Pattern
end SparsePrintedIteration

#print axioms SparsePrintedIteration.Pattern.trial_eq
