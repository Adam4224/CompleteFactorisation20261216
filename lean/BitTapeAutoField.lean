module

public import BitTapeFieldSearchPrepare
public import BitTapePipelineRun

@[expose] public section

noncomputable section
namespace BitTape.AutoField
open SparseSolverField (width width_pos)
open SparseFieldSeedSearch (picked)
open BitTape.Pipeline (Stack)
open BitTape.Compact (bin)
open BitTape.Pass (weight)
open BitSparseCost (front)
open SparsePrintedIteration (Pattern)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
set_option synthInstance.maxSize 100000
variable {m n w : ℕ}

def link : Link Pair.Port Stack where
  toSlot
    | .x => some (.inr .key)
    | .arg => some (.inr .k)
    | .first => some (.inl (.inl .literal))
    | .second => some (.inr .m)
  fromSlot
    | .inr .key => some .x
    | .inr .k => some .arg
    | .inl (.inl .literal) => some .first
    | .inr .m => some .second
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by rintro ((j|j)|j) i h <;> cases j <;> cases h <;> rfl

def prepare := link.subcall FieldSearch.program
def raw (m n w i : ℕ) (a : List Cell) :=
  Pipeline.bank 0 n w 0 i (bin m) (Trial.bank {} {edge := a})

theorem prepare_exec (pos : 0 < m) (n w i : ℕ) (a : List Cell) :
    prepare.Exec (raw m n w i a)
      (Pipeline.input m n w (width m) i (FieldSearch.polynomial m pos) a) (FieldSearch.ticks m) := by
  apply link.subrun (FieldSearch.run pos)
  · intro j;cases j <;> rfl
  · intro j;cases j <;> rfl
  · rintro ((j|j)|j) h <;> cases j <;> first | rfl | cases h

def program := prepare.draw.seq Pipeline.program
def ticks (b m n w : ℕ) := FieldSearch.ticks m+1+Pipeline.ticks b m n w (width m)

variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (P : Pattern A) (i : R)
def seed (i : R) := picked (width (Fintype.card R)) (width_pos
  (Fintype.card_pos_iff.mpr (show Nonempty R from ⟨i⟩)))
def initial (w : ℕ) := raw (Fintype.card R) (Fintype.card C) w (P.rowOrder i).val
  (Trial.matrix (front P) w)

theorem run (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (v : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))) :
    program.Exec (initial P i w)
      (Pipeline.after (seed i) P i (Law.seeds (seed i) P v) w) (LiteralSparsePacket.write v)
      (ticks (weight (front P)) (Fintype.card R) (Fintype.card C) w) := by
  have pos : 0 < Fintype.card R := Fintype.card_pos_iff.mpr ⟨i⟩
  have a := prepare_exec pos (Fintype.card C) w (P.rowOrder i).val (Trial.matrix (front P) w)
  exact a.draw.seq (Pipeline.run (seed i) P i (width_pos pos) hm hn v)

end BitTape.AutoField
#print axioms BitTape.AutoField.run
