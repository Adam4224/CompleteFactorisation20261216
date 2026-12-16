module

public import BitTapeScaleRunCore

@[expose] public section

/-! Transpose a stream of marked column blocks. The controller holds one
residual matrix at a time and emits completed rows into a reverse buffer. -/
namespace BitTape.Transpose

inductive Stack where
  | src
  | columns
  | scratch
  | reverseOut
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src, .columns, .scratch, .reverseOut}
  complete s := by cases s <;> simp

inductive PC where
  | start
  | detach
  | mount
  | pick
  | take
  | copy
  | clear
  | emit
  | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start, .detach, .mount, .pick, .take, .copy, .clear, .emit, .done}
  complete q := by cases q <;> simp

def store (a c s o : List Cell) : Store Stack Cell
  | .src => a
  | .columns => c
  | .scratch => s
  | .reverseOut => o

def actions (a c s o : Cmd Cell) : Stack → Cmd Cell
  | .src => a
  | .columns => c
  | .scratch => s
  | .reverseOut => o

def idle : Stack → Cmd Cell := fun _ => .stay

def rule : Rule Stack Cell PC
  | .start, v =>
    match v .src with
    | none => (.emit, idle)
    | some _ => (.detach, idle)
  | .detach, v =>
    match v .src with
    | none => (.done, idle)
    | some .mark => (.mount, actions .pop .stay (.push .mark) .stay)
    | some c => (.detach, actions .pop .stay (.push c) .stay)
  | .mount, v =>
    match v .scratch with
    | none => (.pick, idle)
    | some c => (.mount, actions .stay (.push c) .pop .stay)
  | .pick, v =>
    match v .columns with
    | some (.bit _) => (.take, idle)
    | _ => (.clear, idle)
  | .take, v =>
    match v .columns with
    | some (.bit b) => (.copy, actions .stay .pop .stay (.push (.bit b)))
    | some .mark => (.mount, actions .stay .pop (.push .mark) (.push .last))
    | _ => (.done, idle)
  | .copy, v =>
    match v .columns with
    | some (.bit b) => (.copy, actions .stay .pop (.push (.bit b)) .stay)
    | some .last => (.take, actions .stay .pop (.push .last) .stay)
    | _ => (.done, idle)
  | .clear, v =>
    match v .columns with
    | some .last => (.clear, actions .stay .pop .stay .stay)
    | some .mark => (.start, actions .stay .pop .stay (.push .mark))
    | _ => (.done, idle)
  | .emit, v =>
    match v .reverseOut with
    | none => (.done, idle)
    | some c => (.emit, actions (.push c) .stay .stay .pop)
  | .done, _ => (.done, idle)

theorem stopped : Stopped rule .done := fun _ => rfl

end BitTape.Transpose
