module

public import BitTapePipelineRate
public import BitTapeFairTrial

@[expose] public section

/-! Read the actual output heads in the stopped physical configuration.
The marked binary null vector is sound on every stream. The error
bound only needs feasibility for the distinguished row. -/
noncomputable section
namespace BitTape.Pipeline
open BitZFair (law)
open MeasureTheory
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds execute)
open SparseSolverField (Seed width)
open SparseSequentialProducts (coordinates)
open BitSparseCost (front canonical)
open BitTape.Pass (weight)
open BitTape.Site (keyWidth key_fit)
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 100000
variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (s : Seed (width (Fintype.card R))) (P : Pattern A) (i : R)

def time := cost (weight (front P)) (Fintype.card R) (Fintype.card C)
def fromInput (p : ℕ) :=
  enter program.start (Block.fill program.Aux (initial s P i (keyWidth (Fintype.card R) (Fintype.card C)))) p

def stoppedState (p : ℕ) (r : Stream) :=
  enter program.done (Block.fill program.Aux
    (after s P i (sample s P p r) (keyWidth (Fintype.card R) (Fintype.card C))))
    (p+Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R)))

def reply (p : ℕ) (r : Stream) := (canonical s P i (sample s P p r)).reply

def statusPort : Stack ⊕ program.Aux := .inl (.inl (.inr .status))
def answerPort : Stack ⊕ program.Aux := .inl (.inl (.inr .ans))

theorem positive (i : R) : 0<width (Fintype.card R) :=
  SparseSolverField.width_pos (Fintype.card_pos_iff.mpr ⟨i⟩)

theorem reaches (p : ℕ) (r : Stream) :
    let m := Fintype.card R
    let n := Fintype.card C
    machine.Halts r (fromInput s P i p)
      (enter program.done (Block.fill program.Aux (after s P i (sample s P p r) (keyWidth m n)))
        (p+Law.size m n (width m))) (time P) :=
  halts s P i (positive i) (key_fit _ _).1 (key_fit _ _).2 p r

theorem physical (p : ℕ) (r : Stream) :
    let m := Fintype.card R
    let n := Fintype.card C
    let v := stoppedState s P i p r
    machine.Halts r (fromInput s P i p) v (time P) ∧
      v.cursor = p+(3*m+n)*width m ∧
      (v.tapes statusPort).head = some (.bit (reply s P i p r).isSome) ∧
      v.tapes answerPort = load (Validate.binary (keyWidth m n) (reply s P i p r)) := by
  intro m n v
  have h := reaches s P i p r
  exact ⟨h,rfl,load_head [Cell.bit (reply s P i p r).isSome],rfl⟩

end BitTape.Pipeline
#print axioms BitTape.Pipeline.physical
