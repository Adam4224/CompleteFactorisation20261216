module

public import BitTapeScaleMathPhysical
public import BitTapePorts
public import BitTapeChain
public import BitTapeTransposeRule

@[expose] public section

/-! Physical mask preparation. The two input tapes are retained.
The destination holds the temporary column stream between the two
passes and the transposed masks at termination. -/
namespace BitTape.MaskGen
open SparseBitPolynomial (Word)
open SparseBitField (seedWord)
open SparseSequentialBits (Tape)
open SparseSolverField (Seed)
open SparseBitSeed (search candidates exact_word)
open SparseFieldSeedSearch (picked)
open BitTape.ScaleMath (columnBlocks blocks)
open BitTape.Column (source modulus)
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
variable {k : ℕ}

abbrev Stack := Column.Stack
abbrev PC := Column.PC ⊕ Transpose.PC
abbrev setup := Column.setup

def wires : Ports Transpose.Stack Stack where
  slot
    | .src => .dst
    | .columns => .work
    | .scratch => .tmp
    | .reverseOut => .acc
  owner
    | .dst => some .src
    | .work => some .columns
    | .tmp => some .scratch
    | .acc => some .reverseOut
    | _ => none
  own i := by cases i <;> rfl
  unique j i h := by cases j <;> cases i <;> first | rfl | contradiction

def start : PC := .inl .start
def done : PC := .inr .done
def rule : Rule Stack Cell PC :=
  chain Column.rule .done (wires.wire Transpose.rule) .start
def result (f : Word) (d : Tape k) := (blocks f d).flatMap ScaleRun.masks
def price (k n : ℕ) := (n+1)*(100*(k+1)^3+100)

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (wires.stopped Transpose.stopped)

theorem restored (x m z : List Cell) :
    wires.put (setup x m []) (Transpose.store z [] [] []) = setup x m z := by
  funext i; cases i <;> rfl

theorem length_result (f : Word) (d : Tape k) :
    (result f d).length = d.length * (k*(k+1)+1) := by
  induction d with
  | nil => simp [result,blocks]
  | cons x d ih =>
    change (ScaleRun.masks (ScaleMath.masks f x.2) ++ result f d).length = _
    rw [List.length_append,Column.width_block _ (ScaleMath.masks_width f x.2),
      ScaleMath.length_masks,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end BitTape.MaskGen
#print axioms BitTape.MaskGen.length_result
