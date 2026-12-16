module

public import BitTapeObserve
public import BitSparseCost

@[expose] public section

/-! The observer's returned tapes are the literal chronological field
samples and the final iterated vector of the printed single-field solver. -/
noncomputable section
namespace BitTape.Sparse
open SparsePrintedIteration (Pattern)
open SparseSolverField (Seed)
open SparseSequentialBits (encoded actual_step actual_observations)
open SparseBitField (seedWord)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseCost (front back front_edges back_edges encode_keyed)
open BitSparseIndexed (advance_value observe_value keyed)
open BitTape.Pass (weight vector)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
variable {A : Matrix R C (ZMod 2)} {k w : ℕ} (s : Seed k) (P : Pattern A)

def rowInput (v : R → s.Scalar) := BitSparseCost.encode s (v ∘ P.rowOrder.symm)
def colInput (v : C → s.Scalar) := BitSparseCost.encode s (v ∘ P.colOrder.symm)
def scalarWord (a : s.Scalar) := encode (s.codec.symm a)

variable (d : R → s.Scalar) (e : C → s.Scalar)

theorem advance_actual (x : R→s.Scalar) (z : Table (Fintype.card R) (Code k))
    (hz : keyed z = encoded s (x ∘ P.rowOrder.symm)) :
    keyed (Iterate.step s (front P) (back P) (rowInput s P d) (colInput s P e) z) =
      encoded s (P.advance d e x ∘ P.rowOrder.symm) := by
  rw [Iterate.step,advance_value,front_edges,back_edges,rowInput,colInput,encode_keyed,encode_keyed,hz]
  exact actual_step s P d e x

theorem iterate_actual (t : ℕ) (x : R→s.Scalar) :
    keyed ((Iterate.step s (front P) (back P) (rowInput s P d) (colInput s P e))^[t] (rowInput s P x)) =
      keyed (rowInput s P ((P.advance d e)^[t] x)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply Eq.trans (advance_actual s P d e ((P.advance d e)^[t] x) _
      (ih.trans (encode_keyed s _)))
    exact (encode_keyed s _).symm

theorem samples_actual (u : R→s.Scalar) (t : ℕ) (x : R→s.Scalar) :
    Sample.samples s (front P) (back P) (rowInput s P d) (colInput s P e) (rowInput s P u)
      t (rowInput s P x) = (P.observe d e u t x).map (scalarWord s) := by
  unfold Sample.samples rowInput colInput
  rw [observe_value,front_edges,back_edges,encode_keyed,encode_keyed,encode_keyed,encode_keyed,
    ←actual_observations s P,List.map_map]
  apply List.map_congr_left
  intro a _
  simp [scalarWord]

local instance pcEq : DecidableEq Sample.PC := inferInstance

theorem observe_actual (u : R→s.Scalar) (t : ℕ) (x : R→s.Scalar)
    (hm : Fintype.card R ≤ 2^w) (hn : Fintype.card C ≤ 2^w) (p : ℕ) (r : Stream) :
    let a := Sample.prepared s (front P) (back P) (rowInput s P d) (colInput s P e) (rowInput s P u) w
    (compile Observe.rule Observe.done).Halts r
      (enter Observe.start (Observe.setup a (vector w (rowInput s P x)) (Sample.counter t)) p)
      (enter Observe.done (Observe.setup a (vector w (rowInput s P ((P.advance d e)^[t] x)))
        (((P.observe d e u t x).map (scalarWord s)).flatMap ScaleRun.maskRow)) p)
      (240*(t+1)*(weight (front P)+weight (back P)+Fintype.card R+Fintype.card C+1)*(w+k+3)^2) := by
  have h := Observe.halts s (front P) (back P) (rowInput s P d) (colInput s P e) (rowInput s P u)
    hm hn t (rowInput s P x) p r
  dsimp only at h
  rw [samples_actual,vector,vector,iterate_actual] at h
  exact h

end BitTape.Sparse
#print axioms BitTape.Sparse.observe_actual
