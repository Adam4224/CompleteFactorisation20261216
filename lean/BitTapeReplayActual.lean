module

public import BitTapeReplayLoad
public import BitTapeColumnPerm

@[expose] public section

/-! Exact patterned evaluation for the physical column order.
Allow the empty polynomial and any number of zero high words. -/
noncomputable section
namespace BitTape.ReplayLoad
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536

open SparseSupportTranspose (columns)
open SparseRecoveryCodec (Code PolyTape interpret)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparsePrintedIteration (Pattern buffer_eq)
open BitSparseCost (front back front_edges back_edges encode_keyed)
open BitSparseIndexed (replay keyed replay_value)
open Sparse (rowInput colInput column_product)
open BitTape.Field (literal poly)
open Pass (weight vector)
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)} {k w : ℕ} (s : Seed k) (P : Pattern A)
variable (d : R→s.Scalar) (e : C→s.Scalar)

omit [DecidableEq R] [DecidableEq C] in
theorem column_replay (p : PolyTape k) (x : R→s.Scalar) :
    let u := rowInput s P d
    let v := colInput s P e
    replay (seedWord s) (front P) (columns (front P).get) u v p (rowInput s P x) =
      replay (seedWord s) (front P) (back P) u v p (rowInput s P x) := by
  intro u v
  generalize rowInput s P x=z
  induction p generalizing z with
  | nil => rfl
  | cons a p ih =>
    rw [replay,replay]
    simp only [BitSparseIndexed.advance,column_product,ih]

omit [DecidableEq R] [DecidableEq C] in
private theorem combine_nil (p : Polynomial s.Scalar) (n i : ℕ) (x : R→s.Scalar)
    (h : ∀ j, i≤j → p.coeff j=0) : P.combine d e p n i x=0 := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [Pattern.combine,buffer_eq,ih _ _ (fun j hj=>h _ (by omega)),h _ le_rfl,zero_smul,zero_add]

omit [DecidableEq R] [DecidableEq C] in
theorem combine_width (p : Polynomial s.Scalar) (n m i : ℕ) (x : R→s.Scalar)
    (hn : ∀ j, i+n≤j → p.coeff j=0) (hm : ∀ j, i+m≤j → p.coeff j=0) :
    P.combine d e p n i x=P.combine d e p m i x := by
  induction n generalizing m i x with
  | zero => exact (combine_nil s P d e p m i x hn).symm
  | succ n ih =>
    cases m with
    | zero => exact combine_nil s P d e p (n+1) i x hm
    | succ m =>
      rw [Pattern.combine,Pattern.combine,ih m (i+1) _ (fun j hj=>hn _ (by omega))
        (fun j hj=>hm _ (by omega))]

theorem replay_actual (p : PolyTape k) (x : R→s.Scalar) :
    keyed (replay (seedWord s) (front P) (columns (front P).get) (rowInput s P d) (colInput s P e)
      p (rowInput s P x)).1 =
    keyed (rowInput s P (P.evaluate d e (interpret s p) x)) := by
  have eq := column_replay s P d e p x
  dsimp only at eq
  rw [eq,replay_value,front_edges,back_edges]
  simp only [rowInput,colInput,encode_keyed]
  rw [SparseSequentialEvaluation.eval_combine s P d e (interpret s p) p 0 x
    (fun j _=>by simp [SparseRecoveryCodec.coeff_interpret]), Pattern.evaluate]
  have h := combine_width s P d e (interpret s p) p.length ((interpret s p).natDegree+1) 0 x
    (by
      intro j hj
      rw [SparseRecoveryCodec.coeff_interpret,List.getD_eq_default _ _ (by omega),
        SparseRecoveryCodec.codec_zero])
    (by intro j hj; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  rw [h]

theorem actual_run (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (p : PolyTape k) (x : R→s.Scalar) :
    let fw := front P
    let bw := columns fw.get
    let u := Advance.prepared s fw bw (rowInput s P d) (colInput s P e) w
    let f := literal (seedWord s)
    Runs rule start (setup u (vector w (rowInput s P x)) f (poly p))
      done (setup u (vector w (rowInput s P (P.evaluate d e (interpret s p) x))) f (poly p))
      (price (weight fw) (weight bw) (Fintype.card R) (Fintype.card C) w k p.length) := by
  have h := run s (front P) (columns (front P).get) (rowInput s P d) (colInput s P e)
    hm hn p (rowInput s P x)
  dsimp only at h
  simp only [vector,replay_actual] at h
  exact h

theorem actual (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (p : PolyTape k) (x : R→s.Scalar) (i : ℕ) (r : Stream) :
    let fw := front P
    let bw := columns fw.get
    let u := Advance.prepared s fw bw (rowInput s P d) (colInput s P e) w
    let f := literal (seedWord s)
    (compile rule done).Halts r
      (enter start (setup u (vector w (rowInput s P x)) f (poly p)) i)
      (enter done (setup u (vector w (rowInput s P (P.evaluate d e (interpret s p) x))) f (poly p)) i)
      (500*(p.length+1)*(weight fw+weight bw+Fintype.card R+Fintype.card C+1)*(w+k+3)^3) := by
  have h := halts s (front P) (columns (front P).get) (rowInput s P d) (colInput s P e)
    hm hn p (rowInput s P x) i r
  dsimp only at h
  simp only [vector,replay_actual] at h
  exact h

end BitTape.ReplayLoad
#print axioms BitTape.ReplayLoad.actual
