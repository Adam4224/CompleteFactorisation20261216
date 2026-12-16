module

public import BitTapeAutoField
public import BitTapeFieldSearchRate
public import BitTapePipelineFair

@[expose] public section

/-! End-to-end physical trial including field selection from the row
count. The column count and key width remain unary layout data. -/
noncomputable section
namespace BitTape.AutoField
open SparsePrintedIteration (Pattern)
open SparseSolverField (width)
open BitSparseCost (front canonical)
open BitTape.Pass (weight)
open BitTape.Site (keyWidth key_fit)
open BitTape.Pipeline (Stack after sample)
open BitYBackend (Rate Cost)
set_option maxRecDepth 35000
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 100000
def cost (b m n : ℕ) := 2*ticks b m n (keyWidth m n)

theorem rate {X : ℕ → Type} {a : ℝ} {i m n : Cost X}
    (inc : Rate a i) (rows : Rate a m) (cols : Rate a n) :
    Rate (2*a) (fun N z => cost (i N z) (m N z) (n N z)) := by
  have base := (Rate.c 2).left ((FieldSearch.rate rows).add ((Rate.c 1).widen rows.double.sign))
  refine (base.add (Pipeline.rate inc rows cols)).mono (Filter.Eventually.of_forall ?_)
  intro N z
  unfold cost ticks Pipeline.cost
  rw [Nat.mul_add]

def machine := Draw.compile program.rule program.done
variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (P : Pattern A) (i : R)

def time := cost (weight (front P)) (Fintype.card R) (Fintype.card C)
def fromInput (p : ℕ) :=
  enter program.start (Block.fill program.Aux (initial P i (keyWidth (Fintype.card R) (Fintype.card C)))) p

def stoppedState (p : ℕ) (r : Stream) :=
  enter program.done (Block.fill program.Aux
    (after (seed i) P i (sample (seed i) P p r) (keyWidth (Fintype.card R) (Fintype.card C))))
    (p+Law.size (Fintype.card R) (Fintype.card C) (width (Fintype.card R)))

def reply (p : ℕ) (r : Stream) := (canonical (seed i) P i (sample (seed i) P p r)).reply

def statusPort : Stack ⊕ program.Aux := .inl (.inl (.inr .status))
def answerPort : Stack ⊕ program.Aux := .inl (.inl (.inr .ans))


theorem reaches (p : ℕ) (r : Stream) :
    machine.Halts r (fromInput P i p) (stoppedState P i p r) (time P) := by
  let m := Fintype.card R
  let n := Fintype.card C
  let v := Packet.sample 0 m n (width m) r p
  have h := (run P i (key_fit _ _).1 (key_fit _ _).2 v).paid p r ((Packet.covers_write r p v).mpr rfl)
  rw [Law.write_length] at h
  exact h

theorem physical (p : ℕ) (r : Stream) :
    let m := Fintype.card R
    let n := Fintype.card C
    let v := stoppedState P i p r
    machine.Halts r (fromInput P i p) v (time P) ∧
      v.cursor = p+(3*m+n)*width m ∧
      (v.tapes statusPort).head = some (.bit (reply P i p r).isSome) ∧
      v.tapes answerPort = load (Validate.binary (keyWidth m n) (reply P i p r)) := by
  intro m n v
  have h := reaches P i p r
  exact ⟨h,rfl,load_head [Cell.bit (reply P i p r).isSome],rfl⟩


def failed (p : ℕ) := Pipeline.negative machine (fromInput P i p) (time P) statusPort

theorem failed_eq (p : ℕ) : failed P i p = Fair.failed (seed i) P i p := by
  apply Set.ext
  intro r
  have h := physical P i p r
  exact Pipeline.negative_iff h.1 h.2.2.1

end BitTape.AutoField
#print axioms BitTape.AutoField.rate
#print axioms BitTape.AutoField.physical
#print axioms BitTape.AutoField.failed_eq
