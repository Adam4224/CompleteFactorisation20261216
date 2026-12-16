module

public import BitTapeLawKeyed
public import BitTapePacket

@[expose] public section

/-! Draw all four packets and key the starting vector. The caller
supplies a single key-width template in addition to the three retained
unary counts. Only the sampler accesses the random stream. -/
noncomputable section
namespace BitTape.Packet.Keyed
open SparseSolverField (Seed width)
open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds events)
open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code)
open BitSparseIndexed (keyed tabulate)
open BitTape.Law (Input seeds)
open BitTape.Pass (vector)
open BitTape.Field (poly)
open BitTape.Sparse (rowInput colInput)
open LiteralSparseFair (Raw)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 14000
variable {R C : Type} [Fintype R] [Fintype C]
variable {A : Matrix R C (ZMod 2)} {k : ℕ}

def sampleLink : Link Packet.Stack Stack where
  toSlot
    | .m => some .m
    | .n => some .n
    | .k => some .k
    | .d => some .d
    | .e => some .e
    | .v => some .plain
    | .u => some .u
    | _ => none
  fromSlot
    | .m => some (.m)
    | .n => some (.n)
    | .k => some (.k)
    | .d => some (.d)
    | .e => some (.e)
    | .plain => some (.v)
    | .u => some (.u)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro j i h; cases j <;> cases h <;> rfl


def sample := sampleLink.drawCall Packet.rule Packet.start Packet.done Packet.stopped
def program := sample.seq finish.draw

def price (m n k w : ℕ) := Packet.price 0 m n k+1+indexPrice m k w

theorem price_le (m n k w : ℕ) :
    price m n k w ≤ 32*(m+n+1)*(w+k+1) := by
  unfold price Packet.price indexPrice Key.price
  ring_nf
  omega

theorem sample_run {m n : ℕ} (w : ℕ) (t : Input m n k) :
    sample.Exec (initial m n k w) (loaded w t) (LiteralSparsePacket.write t)
      (Packet.price 0 m n k) := by
  apply sampleLink.drawInvoke Packet.stopped (Packet.run t)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro j h; cases j <;> first | rfl | cases h

variable (s : Seed k) (P : Pattern A) (w : ℕ)

theorem run (t : Input (Fintype.card R) (Fintype.card C) k) :
    program.Exec (initial (Fintype.card R) (Fintype.card C) k w)
      (result s P (seeds s P t) w) (LiteralSparsePacket.write t)
      (price (Fintype.card R) (Fintype.card C) k w) := by
  have h := (sample_run w t).seq (finish_run s P w t).draw
  rw [List.append_nil] at h
  exact h

theorem paid (t : Input (Fintype.card R) (Fintype.card C) k) :
    program.Paid (initial (Fintype.card R) (Fintype.card C) k w)
      (result s P (seeds s P t) w) (LiteralSparsePacket.write t)
      (2*price (Fintype.card R) (Fintype.card C) k w) :=
  (run s P w t).paid

theorem raw_run (t : Raw (Law.size (Fintype.card R) (Fintype.card C) k)) :
    program.Exec (initial (Fintype.card R) (Fintype.card C) k w)
      (result s P (Law.rawSeeds s P t) w) t.val
      (price (Fintype.card R) (Fintype.card C) k w) := by
  have h := run s P w ((Law.fair _ _ _).symm t)
  rw [Law.decode_write] at h
  exact h

theorem raw_paid (t : Raw (Law.size (Fintype.card R) (Fintype.card C) k)) :
    program.Paid (initial (Fintype.card R) (Fintype.card C) k w)
      (result s P (Law.rawSeeds s P t) w) t.val
      (2*price (Fintype.card R) (Fintype.card C) k w) :=
  (raw_run s P w t).paid

end BitTape.Packet.Keyed
#print axioms BitTape.Packet.Keyed.paid
#print axioms BitTape.Packet.Keyed.raw_paid
