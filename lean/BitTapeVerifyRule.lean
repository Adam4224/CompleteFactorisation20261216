module

public import BitTapeRecord
public import BitXHeapVerify

@[expose] public section

/-! The exit verifier compares equal-width words and runs long
remainder. Each subtract/restore round works on a bounded window. -/
namespace BitTape.Verify

inductive Stack where
  | x
  | d
  | xBack
  | dBack
  | rem
  | oldBack
  | diffBack
  | status
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.x,.d,.xBack,.dBack,.rem,.oldBack,.diffBack,.status}
  complete i := by cases i <;> simp

inductive PC where
  | scan (first high borrow : Bool)
  | rewindDiv (gate : Bool)
  | loop (gate : Bool)
  | subtract (gate borrow : Bool)
  | restore (gate borrow : Bool)
  | zeroRem (ok : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x d a b r old diff s : List Cell) : Store Stack Cell
  | .x => x
  | .d => d
  | .xBack => a
  | .dBack => b
  | .rem => r
  | .oldBack => old
  | .diffBack => diff
  | .status => s

def setup (x d status : List Cell) := store x d [] [] [] [] [] status

def actions (x d a b r old diff s : Cmd Cell) : Stack → Cmd Cell
  | .x => x
  | .d => d
  | .xBack => a
  | .dBack => b
  | .rem => r
  | .oldBack => old
  | .diffBack => diff
  | .status => s

def idle : Stack → Cmd Cell := fun _ => .stay

def start : PC := .scan true false false

def rule : Rule Stack Cell PC
  | .scan first high borrow, v =>
    match v .x, v .d with
    | some (.bit a), some (.bit d) =>
      (.scan false (if first then high else high || d) (BitXHeap.subDigit d a borrow).2,
        actions .pop .pop (.push (.bit a)) (.push (.bit d)) (.push (.bit false)) .stay .stay .stay)
    | none, none => (.rewindDiv (high && borrow), idle)
    | _, _ => (.done, idle)
  | .rewindDiv gate, v =>
    match v .dBack with
    | none => (.loop gate, idle)
    | some d => (.rewindDiv gate, actions .stay (.push d) .stay .pop .stay .stay .stay .stay)
  | .loop gate, v =>
    match v .xBack with
    | none => (.zeroRem gate, idle)
    | some c => (.subtract gate false, actions (.push c) .stay .pop .stay (.push c) .stay .stay .stay)
  | .subtract gate borrow, v =>
    match v .rem, v .d with
    | some (.bit r), some (.bit d) =>
      let diff := BitXHeap.subDigit r d borrow
      (.subtract gate diff.2, actions .stay .pop .stay (.push (.bit d)) .pop (.push (.bit r)) (.push (.bit diff.1)) .stay)
    | some (.bit r), none =>
      (.restore gate (BitXHeap.subDigit r false borrow).2, actions .stay .stay .stay .stay .pop .stay .stay .stay)
    | _, _ => (.done, idle)
  | .restore gate borrow, v =>
    match v .dBack,v .oldBack,v .diffBack with
    | some d,some r,some diff =>
      (.restore gate borrow, actions .stay (.push d) .stay .pop (.push (if borrow then r else diff)) .pop .pop .stay)
    | none,none,none => (.loop gate, idle)
    | _,_,_ => (.done, idle)
  | .zeroRem ok, v =>
    match v .rem with
    | none => (.done, actions .stay .stay .stay .stay .stay .stay .stay (.push (.bit ok)))
    | some (.bit b) => (.zeroRem (ok && !b), actions .stay .stay .stay .stay .pop .stay .stay .stay)
    | _ => (.done, idle)
  | .done, _ => (.done, idle)

theorem stopped : Stopped rule .done := fun _ => rfl

@[simp] theorem bits_length (xs : List Bool) : (bits xs).length = xs.length := List.length_map _

end BitTape.Verify
