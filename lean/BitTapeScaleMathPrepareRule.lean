module

public import BitTapeScaleMathPrepareBase
public import BitTapeScaleMathSetupBase

@[expose] public section

/-! Fixed ten-tape controller for setup from a literal field word,
including loading and clearing the extra modulus tape. -/
namespace BitTape.MaskPrepare
open SparseBitField (seedWord)
open SparseSolverField (Seed)
open BitTape.Column (source modulus L)
open BitTape.FieldWord (literal)
open BitTape.MaskGen (result)
open SparseSequentialBits (Tape)
variable {k : ℕ}

abbrev PC := (FieldWord.PC ⊕ MaskGen.PC) ⊕ Bool
def start : PC := .inl (.inl (.copy none))
def done : PC := .inr true

def rule : Rule Stack Cell PC :=
  chain (chain load .done (maskWires.wire MaskGen.rule) MaskGen.start)
    (.inr MaskGen.done) clear false

def price (k n : ℕ) := (n+1)*(120*(k+1)^3+120)

theorem stopped : Stopped rule done := chain_stopped _ _ _ clear_stopped

theorem priced (k n : ℕ) :
    FieldWord.cost k + 1 + MaskGen.price k n + 1 + (k+1) ≤ price k n := by
  unfold FieldWord.cost MaskGen.price price
  nlinarith only [Nat.zero_le k,Nat.zero_le n,Nat.zero_le (k*k),Nat.zero_le (k*k*k),
    Nat.zero_le (n*k),Nat.zero_le (n*k*k),Nat.zero_le (n*k*k*k)]

theorem with_modulus (field : Seed k) {x z : L} {n : ℕ}
    (h : Runs MaskGen.rule MaskGen.start (Column.setup x (modulus k (seedWord field)) [])
      MaskGen.done (Column.setup x (modulus k (seedWord field)) z) (MaskGen.price k n)) :
    Runs rule start (setup x (literal (seedWord field)) []) done
      (setup x (literal (seedWord field)) z) (price k n) := by
  let f := seedWord field
  have masks := h.wire maskWires (setup x (literal f) [])
  rw [mask_put,mask_put] at masks
  have first := (load_run field x).follow (loadWires.stopped FieldWord.stopped) masks
  have stop := chain_stopped FieldWord.PC.done load MaskGen.start (maskWires.stopped MaskGen.stopped)
  have last := clear_run x (literal f) (modulus k f) z
  rw [Column.length_modulus] at last
  exact (first.follow stop last).mono (priced k n)

end BitTape.MaskPrepare
#print axioms BitTape.MaskPrepare.with_modulus
