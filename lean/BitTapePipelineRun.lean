module

public import BitTapePipeline
public import BitTapeTemplate
public import BitTapePacketStream

@[expose] public section

/-! End-to-end physical sparse trial from the serialized matrix,
field literal, row key and four unary counts. The machine does not
receive the sample as input. -/
namespace BitTape.Pipeline
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Pass (weight vector zeroRows)
open BitTape.Trial (matrix)
open BitTape.Law (Input seeds)
set_option maxHeartbeats 6800000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 100000
variable {m n k w : ℕ}

def templateLink : Link Template.Stack Stack where
  toSlot
    | .inl j => some (.inl (.inl j))
    | .inr .m => some (.inr .m)
    | .inr .n => some (.inr .n)
    | .inr .w => some (.inr .w)
    | .inr .k => some (.inr .k)
    | .inr .index => some (.inr .index)
    | .inr .bitZero => some (.inl (.inr .binaryZero))
    | .inr .query => some (.inl (.inr .query))
    | .inr .packetKey => some (.inr .key)
    | .inr .indexWork => none
  fromSlot
    | .inl (.inl j) => some (.inl j)
    | .inr .m => some (.inr .m)
    | .inr .n => some (.inr .n)
    | .inr .w => some (.inr .w)
    | .inr .k => some (.inr .k)
    | .inr .index => some (.inr .index)
    | .inl (.inr .binaryZero) => some (.inr .bitZero)
    | .inl (.inr .query) => some (.inr .query)
    | .inr .key => some (.inr .packetKey)
    | _ => none
  forward := by
    rintro (i|i) j h
    · cases h; rfl
    · cases i <;> cases h <;> rfl
  backward := by
    rintro ((j|j)|j) i h
    · cases h; rfl
    · cases j <;> cases h <;> rfl
    · cases j <;> cases h <;> rfl

def prepare := templateLink.subcall Template.block
def program := prepare.draw.seq sampled
def ticks (b m n w k : ℕ) :=
  Template.price m n w k+1+(Packet.Keyed.price m n k w+1+Trial.price b m n w k)

theorem prepare_run (m n w k i : ℕ) (f a : L) :
    prepare.Exec (input m n w k i f a) (ready m n w k i f a) (Template.price m n w k) := by
  apply templateLink.subrun (Template.exec {literal := f} m n w k i)
  · rintro (j|j) <;> cases j <;> rfl
  · rintro (j|j) <;> cases j <;> rfl
  · rintro ((j|j)|j) h <;> cases j <;> first | rfl | cases h

open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds)
open BitSparseCost (front back canonical)
open BitTape.Sparse (rowInput colInput)
variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (s : Seed k) (P : Pattern A) (i : R) (t : Seeds R C s.Scalar)

noncomputable def initial (w : ℕ) :=
  input (Fintype.card R) (Fintype.card C) w k (P.rowOrder i).val
    (Field.literal (seedWord s)) (matrix (front P) w)

theorem run (kp : 0<k) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (v : Input (Fintype.card R) (Fintype.card C) k) :
    program.Exec (initial s P i w) (after s P i (seeds s P v) w) (LiteralSparsePacket.write v)
      (ticks (weight (front P)) (Fintype.card R) (Fintype.card C) w k) :=
  (prepare_run _ _ w k (P.rowOrder i).val (Field.literal (seedWord s))
    (matrix (front P) w)).draw.seq (sampled_run s P i kp hm hn v)

noncomputable def sample (p : ℕ) (r : Stream) :=
  seeds s P (Packet.sample 0 (Fintype.card R) (Fintype.card C) k r p)

def machine := Draw.compile program.rule program.done

theorem halts (kp : 0<k) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (p : ℕ) (r : Stream) :
    let m := Fintype.card R
    let n := Fintype.card C
    machine.Halts r
      (enter program.start (Block.fill program.Aux (initial s P i w)) p)
      (enter program.done (Block.fill program.Aux (after s P i (sample s P p r) w))
        (p+Law.size m n k))
      (2*ticks (weight (front P)) m n w k) := by
  intro m n
  let v := Packet.sample 0 m n k r p
  have h := (run s P i kp hm hn v).paid p r ((Packet.covers_write r p v).mpr rfl)
  rw [Law.write_length] at h
  exact h

theorem finite : Finite (Stack ⊕ program.Aux) ∧ Finite (Control (Stack ⊕ program.Aux) Cell program.PC) :=
  program.finite

end BitTape.Pipeline
#print axioms BitTape.Pipeline.halts
#print axioms BitTape.Pipeline.finite
