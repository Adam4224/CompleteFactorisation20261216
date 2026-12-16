module

public import BitTapeDrawSubcall
public import BitTapeTrialActual
public import BitTapeTemplateLayout
public import BitTapeLawPacket

@[expose] public section

/-! The outer bank preserves dimensions, index, matrix and field on
return. The four random vectors are sampled exactly once. -/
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

abbrev L := List Cell
inductive Extra where
  | m | n | k | w | index | key
  deriving DecidableEq

instance : Fintype Extra :=
  ⟨{.m,.n,.k,.w,.index,.key},by intro i; cases i <;> simp⟩

abbrev Stack := Trial.Stack ⊕ Extra

def bank (m n w k i : ℕ) (key : L) (v : Store Trial.Stack Cell) : Store Stack Cell
  | .inl j => v j
  | .inr .m => List.replicate m .mark
  | .inr .n => List.replicate n .mark
  | .inr .w => List.replicate w .mark
  | .inr .k => List.replicate k .mark
  | .inr .index => bits (low i w)
  | .inr .key => key

def input (m n w k i : ℕ) (f a : L) :=
  bank m n w k i [] (Trial.bank {literal := f} {edge := a})

def ready (m n w k i : ℕ) (f a : L) :=
  bank m n w k i (bits (List.replicate w false))
    (Trial.bank (Template.sitePrepared {literal := f} m n w k) (Trial.live w n i a []))

def output (m n w k i : ℕ) (f a : L) (reply : Solve.Answer) :=
  bank m n w k i [] (Trial.output f a w reply)

def trialLink : Link Trial.Stack Stack where
  toSlot j := some (.inl j)
  fromSlot
    | .inl j => some j
    | .inr _ => none
  forward := by intro i j h; cases h; rfl
  backward := by rintro (j|j) i h <;> cases h; rfl

def packetLink : Link Packet.Keyed.Stack Stack where
  toSlot
    | .m => some (.inr .m)
    | .n => some (.inr .n)
    | .k => some (.inr .k)
    | .key => some (.inr .key)
    | .d => some (.inl (.inl .dRaw))
    | .e => some (.inl (.inl .eRaw))
    | .v => some (.inl (.inl .vector))
    | .u => some (.inl (.inl .uRaw))
    | _ => none
  fromSlot
    | .inr .m => some (.m)
    | .inr .n => some (.n)
    | .inr .k => some (.k)
    | .inr .key => some (.key)
    | .inl (.inl .dRaw) => some (.d)
    | .inl (.inl .eRaw) => some (.e)
    | .inl (.inl .vector) => some (.v)
    | .inl (.inl .uRaw) => some (.u)
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro ((j|j)|j) i h <;> cases j <;> cases h <;> rfl

def trial := trialLink.subcall Trial.program
def draw := packetLink.drawSub Packet.Keyed.program
def sampled := draw.seq trial.draw

open SparsePrintedIteration (Pattern)
open SparseFiniteSolver (Seeds)
open BitSparseCost (front back canonical)
open BitTape.Sparse (rowInput colInput)
variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (s : Seed k) (P : Pattern A) (i : R) (t : Seeds R C s.Scalar)

noncomputable def mounted (w : ℕ) :=
  bank (Fintype.card R) (Fintype.card C) w k (P.rowOrder i).val [] (Trial.actualInput s P i t w)

noncomputable def before (w : ℕ) :=
  ready (Fintype.card R) (Fintype.card C) w k (P.rowOrder i).val
    (Field.literal (seedWord s)) (matrix (front P) w)

noncomputable def after (w : ℕ) :=
  output (Fintype.card R) (Fintype.card C) w k (P.rowOrder i).val
    (Field.literal (seedWord s)) (matrix (front P) w) (canonical s P i t).reply

theorem trial_run (kp : 0<k) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w) :
    trial.Exec (mounted s P i t w) (after s P i t w)
      (Trial.price (weight (front P)) (Fintype.card R) (Fintype.card C) w k) := by
  apply trialLink.subrun (Trial.actual_run s P i t kp hm hn)
  · intro j; rfl
  · intro j; rfl
  · rintro (j|j) h
    · cases h
    · cases j <;> rfl

theorem draw_run (w : ℕ) (v : Input (Fintype.card R) (Fintype.card C) k) :
    draw.Exec (before s P i w) (mounted s P i (seeds s P v) w) (LiteralSparsePacket.write v)
      (Packet.Keyed.price (Fintype.card R) (Fintype.card C) k w) := by
  apply packetLink.drawRun (Packet.Keyed.run s P w v)
  · intro j; cases j <;> rfl
  · intro j; cases j <;> rfl
  · rintro ((j|j)|j) h <;> cases j <;> first | rfl | cases h

theorem sampled_run (kp : 0<k) (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (v : Input (Fintype.card R) (Fintype.card C) k) :
    let m := Fintype.card R
    let n := Fintype.card C
    sampled.Exec (before s P i w) (after s P i (seeds s P v) w) (LiteralSparsePacket.write v)
      (Packet.Keyed.price m n k w+1+Trial.price (weight (front P)) m n w k) := by
  have h := (draw_run s P i w v).seq (trial_run s P i (seeds s P v) kp hm hn).draw
  rw [List.append_nil] at h
  exact h

end BitTape.Pipeline
#print axioms BitTape.Pipeline.sampled_run
