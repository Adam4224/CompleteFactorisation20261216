module

public import BitTapeScaleRunCore

@[expose] public section

/-! One scalar replay update. The coefficient mask block is scanned
once per coordinate. Each selected bit is XORed with the current
accumulator bit when the matching mask terminator is reached. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

abbrev L := List Cell

namespace Add

inductive Stack where
  | x | z | masks | oldX | oldMasks | buffer
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.x,.z,.masks,.oldX,.oldMasks,.buffer},by intro i; cases i <;> simp⟩

def bank {α : Type} (x z m a b o : α) : Stack → α
  | .x => x
  | .z => z
  | .masks => m
  | .oldX => a
  | .oldMasks => b
  | .buffer => o

def setup (x z m : L) : Store Stack Cell := bank x z m [] [] []

inductive PC where
  | start | header | select
  | dot (acc : Bool)
  | restore | rewindMask | finish
  | discard | rewindX | rewindZ | done
  deriving Fintype, DecidableEq, Repr

def idle : Stack → Cmd Cell := fun _ => .stay
def echo (c : Cell) : Stack → Cmd Cell :=
  bank .pop .pop .stay (.push c) .stay (.push c)

def rule : Rule Stack Cell PC
  | .start,h =>
    match h .x with
    | some .mark => (.header,echo .mark)
    | _ => (.discard,idle)
  | .header,h =>
    match h .x with
    | some (.bit d) => (.header,echo (.bit d))
    | some .sep => (.select,echo .sep)
    | _ => (.done,idle)
  | .select,h =>
    match h .masks with
    | some .mark => (.rewindMask,bank .stay .stay .pop .stay (.push .mark) .stay)
    | some _ => (.dot false,idle)
    | none => (.done,idle)
  | .dot acc,h =>
    match h .x,h .masks with
    | some (.bit d), some (.bit c) =>
      (.dot (acc ^^ (c && d)),bank .pop .stay .pop (.push (.bit d)) (.push (.bit c)) .stay)
    | some .last,some .last =>
      match h .z with
      | some (.bit u) =>
        (.restore,bank .stay .pop .pop .stay (.push .last) (.push (.bit (acc ^^ u))))
      | _ => (.done,idle)
    | _,_ => (.done,idle)
  | .restore,h =>
    match h .oldX with
    | some (.bit d) => (.restore,bank (.push (.bit d)) .stay .stay .pop .stay .stay)
    | _ => (.select,idle)
  | .rewindMask,h =>
    match h .oldMasks with
    | some c => (.rewindMask,bank .stay .stay (.push c) .stay .pop .stay)
    | none => (.finish,idle)
  | .finish,h =>
    match h .x with
    | some (.bit d) => (.finish,bank .pop .stay .stay (.push (.bit d)) .stay .stay)
    | some .last => (.start,echo .last)
    | _ => (.done,idle)
  | .discard,h =>
    match h .masks with
    | some .mark => (.rewindX,bank .stay .stay .pop .stay .stay .stay)
    | _ => (.discard,bank .stay .stay .pop .stay .stay .stay)
  | .rewindX,h =>
    match h .oldX with
    | some c => (.rewindX,bank (.push c) .stay .stay .pop .stay .stay)
    | none => (.rewindZ,idle)
  | .rewindZ,h =>
    match h .buffer with
    | some c => (.rewindZ,bank .stay (.push c) .stay .stay .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

end Add
end BitTape.Replay
