module

public import SparseSequentialTrial

@[expose] public section

/-! Astra 6.2. Replay the recovered coefficients with two dense buffers.
At each pass the current vector contributes to the accumulator and is
advanced once. The previous dense vector is never needed again. -/
namespace SparseTailEvaluate
open SparseSolverField SparseBitPolynomial SparseBitField SparseRecoveryCodec SparseSequentialBits
open SparseSequentialEvaluation SparseSequentialProducts SparsePrintedIteration
open scoped Polynomial
set_option maxHeartbeats 5300000
set_option maxRecDepth 15000

def run {k : ℕ} (f : Word) (r c : ℕ) (fw bw : List (ℕ×ℕ)) (d e : Tape k) :
    PolyTape k→Tape k→Tape k→Tape k
  | [],_,a => a
  | b::bs,v,a =>
    run f r c fw bw d e bs (step f r c fw bw d e v) (plusTape a (timesTape f b v))

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)
variable {k : ℕ} (s : Seed k) (d : R→s.Scalar) (e : C→s.Scalar)

theorem run_eq (cs : PolyTape k) (v : R→s.Scalar) (a : Fin (Fintype.card R)→s.Scalar) :
    run (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      cs (encoded s (v ∘ P.rowOrder.symm)) (encoded s a) =
    plusTape (encoded s a)
      (evaluate (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
        (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
        cs (encoded s (v ∘ P.rowOrder.symm))) := by
  induction cs generalizing v a with
  | nil => simp only [run,evaluate,zero_encoded,plus_encoded,add_zero]
  | cons b bs ih =>
    simp only [run,evaluate,actual_step s P,times_encoded s,plus_encoded s]
    rw [ih]
    have dense := eval_combine s P d e (interpret s bs) bs 0 (P.advance d e v)
      (fun j _=>by simp [coeff_interpret])
    rw [dense,plus_encoded,plus_encoded,plus_encoded,add_assoc]

def evaluateTail {k : ℕ} (f : Word) (r c : ℕ) (fw bw : List (ℕ×ℕ)) (d e : Tape k)
    (cs : PolyTape k) (v : Tape k) : Tape k :=
  run f r c fw bw d e cs v (zeroTape v)

theorem evaluate_exact (cs : PolyTape k) (v : R→s.Scalar) :
    evaluateTail (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      cs (encoded s (v ∘ P.rowOrder.symm)) =
    evaluate (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      cs (encoded s (v ∘ P.rowOrder.symm)) := by
  rw [evaluateTail,zero_encoded,run_eq]
  have dense := eval_combine s P d e (interpret s cs) cs 0 v (fun j _=>by simp [coeff_interpret])
  rw [dense,plus_encoded,zero_add]

def trial {k : ℕ} (f : Word) (r c : ℕ) (fw bw : List (ℕ×ℕ)) (i : ℕ)
    (d e v u : Tape k) : Option (List (ℕ×ZMod 2)) :=
  let reads := observations f r c fw bw d e u (2*r) v
  (SparseRecoveryEuclid.recover f r reads).bind (fun p=>
    if shape p then
      SparseSequentialTrial.check c bw i (evaluateTail f r c fw bw d e (SparseRecoveryEuclid.trim p.tail) v)
    else none)

theorem trial_eq (i : ℕ) (v u : R→s.Scalar) :
    trial (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P) i
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      (encoded s (v ∘ P.rowOrder.symm)) (encoded s (u ∘ P.rowOrder.symm)) =
    SparseSequentialTrial.trial (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P) i
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm))
      (encoded s (v ∘ P.rowOrder.symm)) (encoded s (u ∘ P.rowOrder.symm)) := by
  simp only [trial,SparseSequentialTrial.trial,evaluate_exact P s d e]

end SparseTailEvaluate
set_option linter.hashCommand false in
#print axioms SparseTailEvaluate.trial_eq
