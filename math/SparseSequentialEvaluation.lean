module

public import SparseRecoveryTrace

@[expose] public section

/-! Astra 6.2. Evaluate the recovered polynomial on the literal Krylov
tape. The constant and first-shift checks are digit tests on the native
recovered word. -/
namespace SparseSequentialEvaluation
open Polynomial SparseSolverField SparseBitPolynomial SparseBitField
open SparseSequentialJoin SparseSequentialProducts SparsePrintedIteration
open SparseSequentialBits SparseRecoveryCodec
open scoped Polynomial

def zeroTape {k : ℕ} (x : Tape k) : Tape k := x.map (fun p=>(p.1,0))

def plusTape {k : ℕ} (x y : Tape k) : Tape k :=
  List.zipWith (fun p q=>(p.1,p.2+q.2)) x y

def timesTape {k : ℕ} (f : Word) (a : Code k) (x : Tape k) : Tape k :=
  x.map (fun p=>(p.1,prod f a p.2))

def evaluate {k : ℕ} (f : Word) (r c : ℕ) (forward backward : List (ℕ×ℕ))
    (d e : Tape k) : PolyTape k→Tape k→Tape k
  | [],x => zeroTape x
  | a::as,x =>
    plusTape (timesTape f a x)
      (evaluate f r c forward backward d e as (step f r c forward backward d e x))

def shape {k : ℕ} (a : PolyTape k) : Bool :=
  isZeroCode (a.getD 0 0) && !isZeroCode (a.tail.getD 0 0)

variable {k : ℕ} (s : Seed k)

theorem shape_divisor (a : PolyTape k) :
    interpret s a.tail=interpret s a /ₘ X := by
  symm
  apply (div_modByMonic_unique _ (C ((interpret s a).coeff 0)) monic_X ?_).1
  refine ⟨?_,?_⟩
  · cases a with
    | nil => simp [interpret]
    | cons x xs => simp [interpret]
  · rw [degree_X]
    exact degree_C_le.trans_lt (by exact_mod_cast (show 0<1 by omega : (0:ℕ)<1))

theorem shape_test (a : PolyTape k) :
    shape a=true ↔ interpret s a=X*(interpret s a/ₘ X) ∧
      (interpret s a/ₘ X).coeff 0≠0 := by
  rw [←shape_divisor]
  simp only [shape,Bool.and_eq_true,Bool.not_eq_true']
  have tail : isZeroCode (a.tail.getD 0 0)=false ↔ (interpret s a.tail).coeff 0≠0 := by
    rw [coeff_interpret]
    simpa only [Bool.not_eq_true] using not_congr (zero_iff s (a.tail.getD 0 0))
  rw [tail]
  have zero : (interpret s a).coeff 0=0 ↔ interpret s a=X*interpret s a.tail := by
    cases a with
    | nil => simp [interpret]
    | cons x xs =>
      simp only [interpret,List.tail_cons,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
      exact ⟨fun h=>by rw [h,map_zero,zero_add],fun h=>by
        have p := congrArg (fun p : s.Scalar[X]=>p.coeff 0) h
        simpa using p⟩
  rw [zero_iff s _,←coeff_interpret s a 0,zero]

theorem zero_encoded {n : ℕ} (x : Fin n→s.Scalar) :
    zeroTape (encoded s x)=encoded s (0 : Fin n→s.Scalar) := by
  have z : s.codec.symm 0=0 := by apply s.codec.injective; rw [Equiv.apply_symm_apply,codec_zero]
  simp [zeroTape,encoded,coordinates,List.map_map,Function.comp_def,z]

theorem plus_encoded {n : ℕ} (a b : Fin n→s.Scalar) :
    plusTape (encoded s a) (encoded s b)=encoded s (a+b) := by
  have each (i : Fin n) :
      s.codec.symm (a i)+s.codec.symm (b i)=s.codec.symm (a i+b i) := by
    apply s.codec.injective
    rw [codec_add,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  unfold plusTape encoded coordinates
  induction (List.finRange n) with
  | nil => rfl
  | cons i tl ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.zipWith_cons_cons,ih,each]
    rfl

theorem times_encoded {n : ℕ} (a : Code k) (b : Fin n→s.Scalar) :
    timesTape (seedWord s) a (encoded s b)=encoded s (fun i=>s.codec a*b i) := by
  have each (i : Fin n) :
      prod (seedWord s) a (s.codec.symm (b i))=s.codec.symm (s.codec a*b i) := by
    apply s.codec.injective
    rw [codec_prod,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [timesTape,encoded,coordinates,List.map_map,Function.comp_def,each]

section Physical
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)} (P : Pattern A)

theorem eval_combine (d : R→s.Scalar) (e : C→s.Scalar) (p : s.Scalar[X])
    (words : PolyTape k) (start : ℕ) (x : R→s.Scalar)
    (exactCoeff : ∀ j<words.length,s.codec (words.getD j 0)=p.coeff (start+j)) :
    evaluate (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm)) words
      (encoded s (x ∘ P.rowOrder.symm)) =
      encoded s (P.combine d e p words.length start x ∘ P.rowOrder.symm) := by
  induction words generalizing start x with
  | nil => simp only [evaluate,Pattern.combine,zero_encoded,List.length_nil]; rfl
  | cons a t ih =>
    have head := exactCoeff 0 (by simp)
    simp only [List.getD_cons_zero,add_zero] at head
    have rest (j : ℕ) (h : j<t.length) : s.codec (t.getD j 0)=p.coeff (start+1+j) := by
      have eq := exactCoeff (j+1) (by simp; omega)
      rw [List.getD_cons_succ,show start+(j+1)=start+1+j by omega] at eq
      exact eq
    simp only [evaluate,List.length_cons,actual_step s P,times_encoded,head,
      ih (start+1) (P.advance d e x) rest,plus_encoded,Pattern.combine,buffer_eq]
    rfl

theorem evaluate_exact (d : R→s.Scalar) (e : C→s.Scalar) (q : PolyTape k) (x : R→s.Scalar)
    (width : q.length=(interpret s q).natDegree+1) :
    evaluate (seedWord s) (Fintype.card R) (Fintype.card C) (forwardEdges P) (backwardEdges P)
      (encoded s (d ∘ P.rowOrder.symm)) (encoded s (e ∘ P.colOrder.symm)) q
      (encoded s (x ∘ P.rowOrder.symm))=encoded s (P.evaluate d e (interpret s q) x ∘ P.rowOrder.symm) := by
  rw [eval_combine s P d e (interpret s q) q 0 x (fun j _=>by simp [coeff_interpret]),
    Pattern.evaluate,width]

end Physical
end SparseSequentialEvaluation
#print axioms SparseSequentialEvaluation.shape_test
#print axioms SparseSequentialEvaluation.evaluate_exact
