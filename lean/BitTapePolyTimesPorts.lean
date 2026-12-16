module

public import BitTapePolyClean
public import BitTapeReverse
public import BitTapePolyPlus
public import BitTapeFieldScale

@[expose] public section

namespace BitTape.PolyTimes
open SparseRecoveryCodec (Code PolyTape plus times scale)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitTape.Field (literal poly word)
set_option autoImplicit false
set_option maxRecDepth 28000
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 5600000
variable {k : ℕ}

open BitTape.Replay

inductive Extra where
  | q | queue | sum
  deriving DecidableEq

instance : Fintype Extra := ⟨{.q,.queue,.sum},by intro i;cases i <;> simp⟩

abbrev Stack := FieldScale.Stack ⊕ Extra
def store (f q r b c a p y : L) : Store Stack Cell
  | .inl (.inr .save) => y
  | .inl i => FieldScale.setup f c b p i
  | .inr .q => q
  | .inr .queue => r
  | .inr .sum => a

def setup (f q b a : L) := store f q [] b [] a [] []
def frame (f r b a : L) := store f [] r b [] a [] []

def scalePort : Ports FieldScale.Stack Stack where
  slot := .inl
  owner
    | .inl i => some i
    | .inr _ => none
  own _ := rfl
  unique := by
    rintro (j|j) i h
    · exact congrArg Sum.inl (Option.some.inj h.symm)
    · contradiction

def turnPort : Ports Turn.Stack Stack where
  slot
    | .queue => .inr .queue
    | .coeff => .inl (.inl .left)
    | .sum => .inr .sum
    | .scaled => .inl (.inr .dst)
    | .newSum => .inl (.inr .save)
    | .tmp => .inl (.inr .tmp)
  owner
    | .inr .queue => some .queue
    | .inl (.inl .left) => some .coeff
    | .inr .sum => some .sum
    | .inl (.inr .dst) => some .scaled
    | .inl (.inr .save) => some .newSum
    | .inl (.inr .tmp) => some .tmp
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by
    rintro ((i|i)|i) j h <;> cases i <;> cases j <;> first | rfl | cases h

def revPort : Ports Reverse.Stack Stack where
  slot
    | .src => .inr .q
    | .dst => .inr .queue
    | .tmp => .inl (.inr .tmp)
  owner
    | .inr .q => some .src
    | .inr .queue => some .dst
    | .inl (.inr .tmp) => some .tmp
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by
    rintro ((i|i)|i) j h <;> cases i <;> cases j <;> first | rfl | cases h

def addPort : Ports PolyPlus.Stack Stack where
  slot
    | .left => .inl (.inr .dst)
    | .right => .inr .sum
    | .dst => .inl (.inr .save)
    | .oldLeft => .inl (.inr .tmp)
    | .oldRight => .inl (.inr .acc)
    | .buffer => .inl (.inl .right)
  owner
    | .inl (.inr .dst) => some .left
    | .inr .sum => some .right
    | .inl (.inr .save) => some .dst
    | .inl (.inr .tmp) => some .oldLeft
    | .inl (.inr .acc) => some .oldRight
    | .inl (.inl .right) => some .buffer
    | _ => none
  own := by intro i;cases i <;> rfl
  unique := by
    rintro ((i|i)|i) j h <;> cases i <;> cases j <;> first | rfl | cases h


theorem turn_store (f r b c a p y : L) :
    turnPort.put (setup f [] b []) (Turn.setup r c a p y) = store f [] r b c a p y := by
  funext i; rcases i with (i|i)|i <;> cases i <;> rfl

theorem scale_store (f r b c a p : L) :
    scalePort.put (frame f r [] a) (FieldScale.setup f c b p) = store f [] r b c a p [] := by
  funext i; rcases i with (i|i)|i <;> cases i <;> rfl

theorem add_store (f r b c a p y : L) :
    addPort.put (store f [] r b c [] [] []) (PolyPlus.setup p a y) = store f [] r b c a p y := by
  funext i; rcases i with (i|i)|i <;> cases i <;> rfl

theorem rev_store (f q r b : L) :
    revPort.put (setup f [] b []) (Reverse.setup q r) = store f q r b [] [] [] [] := by
  funext i; rcases i with (i|i)|i <;> cases i <;> rfl

abbrev Step := Turn.PC ⊕ FieldScale.PC ⊕ PolyPlus.PC ⊕ Turn.PC
def next : Step := .inl .start
def endStep : Step := .inr (.inr (.inr .done))
def turn := turnPort.wire Turn.rule
def step : Rule Stack Cell Step :=
  chain turn .done
    (chain (scalePort.wire FieldScale.rule) FieldScale.done
      (chain (addPort.wire PolyPlus.rule) PolyPlus.done turn .clearC)
        (.inl PolyPlus.start)) (.inl FieldScale.start)

def loop : Rule Stack Cell (While.PC Step) := While.rule (.inr .queue) step next endStep

abbrev PC := Reverse.PC ⊕ While.PC Step
def start : PC := .inl Reverse.start
def done : PC := .inr While.done
def rule : Rule Stack Cell PC :=
  chain (revPort.wire Reverse.rule) Reverse.done loop While.start

theorem step_stopped : Stopped step endStep :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (chain_stopped _ _ _ (turnPort.stopped Turn.stopped)))

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (While.stopped _ _ _ _)

end BitTape.PolyTimes
#print axioms BitTape.PolyTimes.stopped
