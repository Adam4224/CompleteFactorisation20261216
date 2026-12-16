module

public import SparseBitSeed
public import SparseSequentialProducts

@[expose] public section

/-! Astra 6.2. Literal binary Krylov iteration on sorted sparse
coordinate tapes. Each stream advance gives the same vector, and each
observation gives the same scalar as the checked quotient-field solver. -/
namespace SparseSequentialBits
open Polynomial SparseSolverField SparseBitPolynomial SparseBitField
open SparseSequentialJoin SparseSequentialProducts SparsePrintedIteration
open scoped BigOperators Polynomial

abbrev Tape (k : ℕ) := List (ℕ×Seed.Bits k)

def prod (f : Word) {k : ℕ} (a b : Seed.Bits k) : Seed.Bits k :=
  toBlock (mulMod f k (ofBlock a) (ofBlock b))

def scaleTape (f : Word) {k : ℕ} (d x : Tape k) : Tape k :=
  List.zipWith (fun a b=>(b.1,prod f a.2 b.2)) d x

def step (f : Word) (r c : ℕ) (forward backward : List (ℕ×ℕ)) {k : ℕ}
    (d e x : Tape k) : Tape k :=
  let b := dense c backward x
  let bw := scaleTape f e b
  let a := dense r forward bw
  scaleTape f d a

def read (f : Word) {k : ℕ} (u x : Tape k) : Seed.Bits k :=
  ((scaleTape f u x).map Prod.snd).sum

def observations (f : Word) (r c : ℕ) (forward backward : List (ℕ×ℕ))
    {k : ℕ} (d e u : Tape k) : ℕ→Tape k→List (Seed.Bits k)
  | 0,_ => []
  | i+1,x=>read f u x::observations f r c forward backward d e u i (step f r c forward backward d e x)

variable {k : ℕ} (s : Seed k)

theorem codec_sum (w : List (Seed.Bits k)) : s.codec w.sum=(w.map s.codec).sum := by
  exact s.basis.equivFun.symm.toAddMonoidHom.map_list_sum w

noncomputable def encoded {n : ℕ} (v : Fin n→s.Scalar) : Tape k :=
  coordinates (fun i=>s.codec.symm (v i))

theorem scale_encoded {n : ℕ} (d x : Fin n→s.Scalar) :
    scaleTape (seedWord s) (encoded s d) (encoded s x)=encoded s (fun i=>d i*x i) := by
  have each (i : Fin n) :
      prod (seedWord s) (s.codec.symm (d i)) (s.codec.symm (x i))=s.codec.symm (d i*x i) := by
    apply s.codec.injective
    rw [prod,multiply_correct,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold scaleTape encoded coordinates
  induction (List.finRange n) with
  | nil => rfl
  | cons i tl ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,each]

theorem dense_encoded {n m : ℕ} (support : Fin m→List (Fin n)) (x : Fin n→s.Scalar) :
    dense m (edges support) (encoded s x)=encoded s (fun i=>((support i).map x).sum) := by
  unfold encoded
  rw [apply_dense]
  apply congrArg coordinates
  funext i
  apply s.codec.injective
  rw [Equiv.apply_symm_apply,codec_sum,List.map_map]
  simp only [Function.comp_def,Equiv.apply_symm_apply]

section Physical
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)

theorem forward_encoded (x : C→s.Scalar) :
    dense (Fintype.card R) (forwardEdges P) (encoded s (x ∘ P.colOrder.symm))=
      encoded s (P.forward x ∘ P.rowOrder.symm) := by
  rw [forwardEdges,dense_encoded]
  simp only [Pattern.forward,List.map_map,Function.comp_def,Equiv.symm_apply_apply]

theorem backward_encoded (x : R→s.Scalar) :
    dense (Fintype.card C) (backwardEdges P) (encoded s (x ∘ P.rowOrder.symm))=
      encoded s (P.backward x ∘ P.colOrder.symm) := by
  rw [backwardEdges,dense_encoded]
  simp only [Pattern.backward,List.map_map,Function.comp_def,Equiv.symm_apply_apply]

theorem actual_step (d : R→s.Scalar) (e : C→s.Scalar) (x : R→s.Scalar) :
    step (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      (encoded s (x ∘ P.rowOrder.symm)) =
      encoded s (P.advance d e x ∘ P.rowOrder.symm) := by
  dsimp only [step]
  rw [backward_encoded s P,scale_encoded]
  change scaleTape (seedWord s) (encoded s (d ∘ P.rowOrder.symm))
    (dense (Fintype.card R) (forwardEdges P)
      (encoded s ((fun j=>e j*P.backward x j) ∘ P.colOrder.symm)))=_
  rw [forward_encoded s P,scale_encoded]
  simp only [Pattern.advance,buffer_eq,Function.comp_def]

theorem read_encoded {n : ℕ} (u x : Fin n→s.Scalar) :
    s.codec (read (seedWord s) (encoded s u) (encoded s x))=∑ i : Fin n,u i*x i := by
  rw [read,scale_encoded,codec_sum]
  simp only [encoded,coordinates,List.map_map,Function.comp_def,Equiv.apply_symm_apply]
  have univ : (List.finRange n).toFinset=Finset.univ := by
    ext i
    simp
  rw [←univ]
  exact (List.sum_toFinset _ (List.nodup_finRange n)).symm

theorem actual_observations (d : R→s.Scalar) (e : C→s.Scalar) (u : R→s.Scalar)
    (n : ℕ) (x : R→s.Scalar) :
    (observations (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      (encoded s (u ∘ P.rowOrder.symm)) n (encoded s (x ∘ P.rowOrder.symm))).map s.codec =
      P.observe d e u n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [observations,Pattern.observe,List.map_cons,actual_step s P,ih,read_encoded]
    have sum := Fintype.sum_equiv P.rowOrder.symm
      (fun i : Fin (Fintype.card R)=>(u ∘ P.rowOrder.symm) i*(x ∘ P.rowOrder.symm) i)
      (fun r : R=>u r*x r) (fun _=>rfl)
    rw [sum]

end Physical
end SparseSequentialBits
#print axioms SparseSequentialBits.actual_step
#print axioms SparseSequentialBits.actual_observations
