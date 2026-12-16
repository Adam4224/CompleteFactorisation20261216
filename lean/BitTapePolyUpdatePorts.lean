module

public import BitTapePolyTimes
public import BitTapeErase

@[expose] public section

namespace BitTape.PolyUpdate
open SparseRecoveryCodec (Code PolyTape plus times scale)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

local instance eqStep : DecidableEq PolyTimes.Step := inferInstance
local instance eqTimes : DecidableEq PolyTimes.PC := inferInstance

abbrev L := List Cell
inductive Extra where
  | a | dst
  deriving DecidableEq

instance : Fintype Extra := ⟨{.a,.dst},by intro i; cases i <;> simp⟩
abbrev Stack := PolyTimes.Stack ⊕ Extra

def bank (f q b a p y : L) : Store Stack Cell
  | .inl i => PolyTimes.setup f q b p i
  | .inr .a => a
  | .inr .dst => y

def setup (f q b a y : L) := bank f q b a [] y

def timesPort : Ports PolyTimes.Stack Stack where
  slot := .inl
  owner
    | .inl i => some i
    | .inr _ => none
  own _ := rfl
  unique := by
    rintro (j|j) i h
    · exact congrArg Sum.inl (Option.some.inj h.symm)
    · contradiction

def addPort : Ports PolyPlus.Stack Stack where
  slot
    | .left => .inr .a
    | .right => .inl (.inr .sum)
    | .dst => .inr .dst
    | .oldLeft => .inl (.inr .queue)
    | .oldRight => .inl (.inr .q)
    | .buffer => .inl (.inl (.inr .tmp))
  owner
    | .inr .a => some .left
    | .inl (.inr .sum) => some .right
    | .inr .dst => some .dst
    | .inl (.inr .queue) => some .oldLeft
    | .inl (.inr .q) => some .oldRight
    | .inl (.inl (.inr .tmp)) => some .buffer
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by
    rintro (((i|i)|i)|i) j h <;> cases i <;> cases j <;> first | rfl | cases h


def erasePort : Ports Bool Stack where
  slot
    | false => .inl (.inr .queue)
    | true => .inl (.inr .sum)
  owner
    | .inl (.inr .queue) => some false
    | .inl (.inr .sum) => some true
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro ((i|i)|i) j h
    · contradiction
    · cases i <;> cases j <;> first | rfl | cases h
    · contradiction

theorem times_bank (f q b a p : L) :
    timesPort.put (setup [] [] [] a []) (PolyTimes.setup f q b p) = bank f q b a p [] := by
  funext i; rcases i with i|i
  · rfl
  · cases i <;> rfl

theorem add_bank (f b a p y : L) :
    addPort.put (setup f [] b [] []) (PolyPlus.setup a p y) = bank f [] b a p y := by
  funext i; rcases i with ((i|i)|i)|i <;> cases i <;> rfl

theorem erase_bank (f b a p y : L) :
    erasePort.put (setup f [] b a y) (Erase.store [] p) = bank f [] b a p y := by
  funext i; rcases i with ((i|i)|i)|i <;> cases i <;> rfl

abbrev PC := PolyTimes.PC ⊕ PolyPlus.PC ⊕ Erase.PC
def start : PC := .inl PolyTimes.start
def done : PC := .inr (.inr .done)
def rule : Rule Stack Cell PC :=
  chain (timesPort.wire PolyTimes.rule) PolyTimes.done
    (chain (addPort.wire PolyPlus.rule) PolyPlus.done (erasePort.wire Erase.rule) .right)
      (.inl PolyPlus.start)

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (erasePort.stopped Erase.stopped))

end BitTape.PolyUpdate
#print axioms BitTape.PolyUpdate.stopped
