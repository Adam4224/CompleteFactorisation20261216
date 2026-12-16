module

public import BitTapePreHitMainMarkCore
public import BitTapeAutoField

@[expose] public section

/-! Draw the mark from a tally on the index stack. This supplies the
only row-key input of the deterministic field preparer. -/
noncomputable section
namespace BitTape.PreHit.Main.Mark
open BitTape.Pipeline (Stack)
open BitTape.Pass (weight)
open KalaiExactCoin (Word value encode)
open SparsePrintedIteration (Pattern)
open SparseSolverField (width)
open BitSparseCost (front)
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 120000
variable {m n w j : ℕ}

def link : Link Slot Stack where
  toSlot
    | .index => some (.inr .index)
    | .width => some (.inr .w)
    | _ => none
  fromSlot
    | .inr .index => some .index
    | .inr .w => some .width
    | _ => none
  forward := by intro a b h;cases a <;> cases h <;> rfl
  backward := by rintro (a|a) b h; contradiction; cases a <;> cases h <;> rfl

def block := link.drawCall rule .sample .done stopped

def raw (m n w j : ℕ) (a : L) : Store Stack Cell
  | .inr .index => tally j
  | i => AutoField.raw m n w 0 a i

theorem feed (b : Word j) (a : L) :
    block.Exec (raw m n w j a) (AutoField.raw m n w (value j b) a)
      (encode j b) (price j w) := by
  apply link.drawInvoke stopped (run w b)
  · intro i;cases i <;> rfl
  · intro i;cases i <;> rfl
  · rintro (i|i) h
    · rfl
    · cases i <;> first | rfl | cases h

def program := block.seq AutoField.program
def ticks (b m n w j : ℕ) := price j w + 1 + AutoField.ticks b m n w

variable {R C : Type} [Fintype R] [Fintype C] {A : Matrix R C (ZMod 2)}
variable (P : Pattern A) (i : R)

def initial (w j : ℕ) := raw (Fintype.card R) (Fintype.card C) w j (Trial.matrix (front P) w)

theorem exec (hm : Fintype.card R≤2^w) (hn : Fintype.card C≤2^w)
    (b : Word j) (hi : (P.rowOrder i).val=value j b)
    (v : Law.Input (Fintype.card R) (Fintype.card C) (width (Fintype.card R))) :
    program.Exec (initial P w j)
      (Pipeline.after (AutoField.seed i) P i (Law.seeds (AutoField.seed i) P v) w)
      (encode j b ++ LiteralSparsePacket.write v)
      (ticks (weight (front P)) (Fintype.card R) (Fintype.card C) w j) := by
  have h := feed (w:=w) (m:=Fintype.card R) (n:=Fintype.card C) b (Trial.matrix (front P) w)
  rw [← hi] at h
  exact h.seq (AutoField.run P i hm hn v)

end BitTape.PreHit.Main.Mark
#print axioms BitTape.PreHit.Main.Mark.exec
