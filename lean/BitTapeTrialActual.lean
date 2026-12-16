module

public import BitTapeTrialRun
public import BitTapeReplayActual

@[expose] public section

/-! The physical transpose may enumerate a column in a different
order. The response, including the second product over the binary
field, agrees with the canonical solver for every fixed packet. -/
namespace BitTape.Trial
open SparseSupportTranspose (Table columns)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSequentialProducts (edges)
open BitTape.Pass (weight vector zeroRows)
open BitTape.Site (Layout initial finalLayout)
set_option maxHeartbeats 6800000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds)
open BitSparseCost (front back canonical)
open BitTape.Sparse (rowInput colInput)
variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (s : Seed k) (P : Pattern A) (i : R) (t : Seeds R C s.Scalar)

theorem column_check (z : Table (Fintype.card R) (Code k)) :
    BitSparseCost.check (columns (front P).get) (P.rowOrder i) z =
      BitSparseCost.check (back P) (P.rowOrder i) z := by
  simp only [BitSparseCost.check,Sparse.column_product]

theorem reply_eq :
    reply s (front P) (P.rowOrder i) (rowInput s P t.1.1) (colInput s P t.1.2)
      (rowInput s P t.2.1) (rowInput s P t.2.2) = (canonical s P i t).reply := by
  unfold reply canonical BitSparseCost.trial
  simp only [Sparse.column_observe,ReplayLoad.column_replay,column_check]
  rfl

noncomputable def actualInput (w : ℕ) :=
  input s (front P) (P.rowOrder i) (rowInput s P t.1.1) (colInput s P t.1.2)
    (rowInput s P t.2.1) (rowInput s P t.2.2) w

noncomputable def actualOutput (w : ℕ) :=
  output (Field.literal (seedWord s)) (matrix (front P) w) w (canonical s P i t).reply

theorem actual_run (kp : 0<k) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w) :
    program.Exec (actualInput s P i t w) (actualOutput s P i t w)
      (price (weight (front P)) (Fintype.card R) (Fintype.card C) w k) := by
  have h := run s (front P) (P.rowOrder i) (rowInput s P t.1.1) (colInput s P t.1.2)
    (rowInput s P t.2.1) (rowInput s P t.2.2) kp hm hn (Sparse.front_nd P)
  rw [reply_eq] at h
  exact h

theorem actual (kp : 0<k) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w) :
    program.Paid (actualInput s P i t w) (actualOutput s P i t w)
      (2*price (weight (front P)) (Fintype.card R) (Fintype.card C) w k) :=
  (actual_run s P i t kp hm hn).paid

end BitTape.Trial
#print axioms BitTape.Trial.actual
