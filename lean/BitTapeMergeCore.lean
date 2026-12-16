module

public import BitTapeRecord

@[expose] public section

/-! A fixed six-stack merge. The two history stacks preserve complete
records, so the current value can be replayed for repeated edges and
both inputs can be restored after the scan. -/
namespace BitTape.Merge
set_option autoImplicit false
set_option maxRecDepth 4096



inductive Stack where
  | edges | values | oldEdges | oldValues | buffer | result
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.edges,.values,.oldEdges,.oldValues,.buffer,.result}, by intro i; cases i <;> simp⟩

def bank (e x a b o y : List Cell) : Store Stack Cell
  | .edges => e
  | .values => x
  | .oldEdges => a
  | .oldValues => b
  | .buffer => o
  | .result => y

def setup (e x y : List Cell) := bank e x [] [] [] y

def write (e x a b o y : Cmd Cell) : Stack → Cmd Cell
  | .edges => e
  | .values => x
  | .oldEdges => a
  | .oldValues => b
  | .buffer => o
  | .result => y

inductive Order where
  | lower | same | higher
  deriving DecidableEq, Repr

instance : Fintype Order :=
  ⟨{.lower,.same,.higher}, by intro i; cases i <;> simp⟩

inductive State where
  | start
  | scan (q : Order)
  | skipEdge | skipValue
  | copyEdge | emitSep | copyValue
  | restoreEdge | restoreValue
  | rewindEdges | rewindValues | rewindBuffer
  | done
  deriving Fintype, DecidableEq, Repr

def advance : Order → Bool → Bool → Order
  | .lower, _, _ => .lower
  | .higher, _, _ => .higher
  | .same, false, true => .lower
  | .same, true, false => .higher
  | .same, _, _ => .same

def route : Order → State
  | .lower => .skipEdge
  | .higher => .skipValue
  | .same => .copyEdge

def idle : Stack → Cmd Cell := fun _ => .stay
def both (u v : Cell) := write .pop .pop (.push u) (.push v) .stay .stay
def takeEdge (u : Cell) (c : Cmd Cell) := write .pop .stay (.push u) .stay c .stay
def takeValue (u : Cell) (c : Cmd Cell) := write .stay .pop .stay (.push u) c .stay
def backEdge (u : Cell) := write (.push u) .stay .pop .stay .stay .stay
def backValue (u : Cell) := write .stay (.push u) .stay .pop .stay .stay

def rule : Rule Stack Cell State
  | .start, h =>
    match h .edges, h .values with
    | some .mark, some .mark => (.scan .same, both .mark .mark)
    | _, _ => (.rewindEdges, idle)
  | .scan q, h =>
    match h .edges, h .values with
    | some (.bit u), some (.bit v) => (.scan (advance q u v), both (.bit u) (.bit v))
    | some .sep, some .sep => (route q, both .sep .sep)
    | _, _ => (.done, idle)
  | .skipEdge, h =>
    match h .edges with
    | some .last => (.restoreValue, takeEdge .last .stay)
    | some u => (.skipEdge, takeEdge u .stay)
    | none => (.done, idle)
  | .skipValue, h =>
    match h .values with
    | some .last => (.restoreEdge, takeValue .last .stay)
    | some u => (.skipValue, takeValue u .stay)
    | none => (.done, idle)
  | .copyEdge, h =>
    match h .edges with
    | some .last => (.emitSep, takeEdge .last (.push .mark))
    | some u => (.copyEdge, takeEdge u (.push u))
    | none => (.done, idle)
  | .emitSep, _ => (.copyValue, write .stay .stay .stay .stay (.push .sep) .stay)
  | .copyValue, h =>
    match h .values with
    | some .last => (.restoreValue, takeValue .last (.push .last))
    | some u => (.copyValue, takeValue u (.push u))
    | none => (.done, idle)
  | .restoreEdge, h =>
    match h .oldEdges with
    | some .mark => (.start, backEdge .mark)
    | some u => (.restoreEdge, backEdge u)
    | none => (.done, idle)
  | .restoreValue, h =>
    match h .oldValues with
    | some .mark => (.start, backValue .mark)
    | some u => (.restoreValue, backValue u)
    | none => (.done, idle)
  | .rewindEdges, h =>
    match h .oldEdges with
    | none => (.rewindValues, idle)
    | some u => (.rewindEdges, backEdge u)
  | .rewindValues, h =>
    match h .oldValues with
    | none => (.rewindBuffer, idle)
    | some u => (.rewindValues, backValue u)
  | .rewindBuffer, h =>
    match h .buffer with
    | none => (.done, idle)
    | some u => (.rewindBuffer, write .stay .stay .stay .stay .pop (.push u))
  | .done, _ => (.done, idle)

theorem stopped : Stopped rule .done := fun _ => rfl

end BitTape.Merge
