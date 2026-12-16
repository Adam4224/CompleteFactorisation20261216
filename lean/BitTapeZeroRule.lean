module

public import BitTapeZeroBits

@[expose] public section

/-! A tally cell starts one row. The old low bits go to the reversed
output buffer and the incremented bits go to scratch for restoration. -/
namespace BitTape.Zero

inductive Stack where
  | src
  | counter
  | payload
  | scratch
  | reverseOut
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src, .counter, .payload, .scratch, .reverseOut}
  complete s := by cases s <;> simp

inductive PC where
  | start
  | key (carry : Bool)
  | restoreKey
  | payload
  | restorePayload
  | clearKey
  | clearPayload
  | output
  | done
  deriving Fintype, DecidableEq

def store (a n p s o : List Cell) : Store Stack Cell
  | .src => a
  | .counter => n
  | .payload => p
  | .scratch => s
  | .reverseOut => o

def actions (a n p s o : Cmd Cell) : Stack → Cmd Cell
  | .src => a
  | .counter => n
  | .payload => p
  | .scratch => s
  | .reverseOut => o

def rule : Rule Stack Cell PC
  | .start, v =>
    match v .src with
    | none => (.clearKey, fun _ => .stay)
    | some _ => (.key true, actions .pop .stay .stay .stay .stay)
  | .key carry, v =>
    match v .counter with
    | some (.bit b) => (.key (b && carry), actions .stay .pop .stay (.push (.bit (b != carry))) (.push (.bit b)))
    | _ => (.restoreKey, actions .stay .stay .stay .stay (.push .mark))
  | .restoreKey, v =>
    match v .scratch with
    | none => (.payload, actions .stay .stay .stay .stay (.push .sep))
    | some c => (.restoreKey, actions .stay (.push c) .stay .pop .stay)
  | .payload, v =>
    match v .payload with
    | none => (.restorePayload, actions .stay .stay .stay .stay (.push .last))
    | some c => (.payload, actions .stay .stay .pop (.push c) (.push c))
  | .restorePayload, v =>
    match v .scratch with
    | none => (.start, fun _ => .stay)
    | some c => (.restorePayload, actions .stay .stay (.push c) .pop .stay)
  | .clearKey, v =>
    match v .counter with
    | none => (.clearPayload, fun _ => .stay)
    | some _ => (.clearKey, actions .stay .pop .stay .stay .stay)
  | .clearPayload, v =>
    match v .payload with
    | none => (.output, fun _ => .stay)
    | some _ => (.clearPayload, actions .stay .stay .pop .stay .stay)
  | .output, v =>
    match v .reverseOut with
    | none => (.done, fun _ => .stay)
    | some c => (.output, actions (.push c) .stay .stay .stay .pop)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

namespace Control

variable {a n p s o : List Cell} {c : Cell} {b carry : Bool}

theorem start_cell : Runs rule .start (store (c :: a) n p s o) (.key true) (store a n p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem start_empty : Runs rule .start (store [] n p s o) .clearKey (store [] n p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem key_cell : Runs rule (.key carry) (store a (.bit b :: n) p s o)
    (.key (b && carry)) (store a n p (.bit (b != carry) :: s) (.bit b :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem key_empty : Runs rule (.key carry) (store a [] p s o)
    .restoreKey (store a [] p s (.mark :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem restore_key_cell : Runs rule .restoreKey (store a n p (c :: s) o)
    .restoreKey (store a (c :: n) p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem restore_key_empty : Runs rule .restoreKey (store a n p [] o)
    .payload (store a n p [] (.sep :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem payload_cell : Runs rule .payload (store a n (c :: p) s o)
    .payload (store a n p (c :: s) (c :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem payload_empty : Runs rule .payload (store a n [] s o)
    .restorePayload (store a n [] s (.last :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem restore_payload_cell : Runs rule .restorePayload (store a n p (c :: s) o)
    .restorePayload (store a n (c :: p) s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem restore_payload_empty : Runs rule .restorePayload (store a n p [] o)
    .start (store a n p [] o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem clear_key_cell : Runs rule .clearKey (store a (c :: n) p s o) .clearKey (store a n p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem clear_key_empty : Runs rule .clearKey (store a [] p s o) .clearPayload (store a [] p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem clear_payload_cell : Runs rule .clearPayload (store a n (c :: p) s o) .clearPayload (store a n p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem clear_payload_empty : Runs rule .clearPayload (store a n [] s o) .output (store a n [] s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem output_cell : Runs rule .output (store a n p s (c :: o)) .output (store (c :: a) n p s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem output_empty : Runs rule .output (store a n p s []) .done (store a n p s []) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

end Control
end BitTape.Zero
