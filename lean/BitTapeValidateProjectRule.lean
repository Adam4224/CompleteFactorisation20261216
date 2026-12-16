module

public import BitTapeRecord

@[expose] public section

/-! Project one payload position from every row. The selected position
is a unary tape restored after each row, and the input vector is rewound. -/
namespace BitTape.Validate.ProjectTape

inductive Stack where
  | src
  | pos
  | oldSrc
  | oldPos
  | reverseOut
  | dst
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src,.pos,.oldSrc,.oldPos,.reverseOut,.dst}
  complete i := by cases i <;> simp

inductive PC where
  | start
  | header
  | skip
  | suffix
  | restorePos
  | erasePos
  | restoreSrc
  | restoreOut
  | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start,.header,.skip,.suffix,.restorePos,.erasePos,.restoreSrc,.restoreOut,.done}
  complete q := by cases q <;> simp

def store (x p a b o y : List Cell) : Store Stack Cell
  | .src => x
  | .pos => p
  | .oldSrc => a
  | .oldPos => b
  | .reverseOut => o
  | .dst => y

def setup (x p y : List Cell) := store x p [] [] [] y

def actions (x p a b o y : Cmd Cell) : Stack → Cmd Cell
  | .src => x
  | .pos => p
  | .oldSrc => a
  | .oldPos => b
  | .reverseOut => o
  | .dst => y

def idle : Stack → Cmd Cell := fun _ => .stay
def keep (c : Cell) := actions .pop .stay (.push c) .stay (.push c) .stay

def rule : Rule Stack Cell PC
  | .start, v =>
    match v .src with
    | some .mark => (.header, keep .mark)
    | none => (.erasePos, idle)
    | _ => (.done, idle)
  | .header, v =>
    match v .src with
    | some (.bit b) => (.header, keep (.bit b))
    | some .sep => (.skip, keep .sep)
    | _ => (.done, idle)
  | .skip, v =>
    match v .src, v .pos with
    | some (.bit b), some .mark => (.skip, actions .pop .pop (.push (.bit b)) (.push .mark) .stay .stay)
    | some (.bit b), none => (.suffix, keep (.bit b))
    | _, _ => (.done, idle)
  | .suffix, v =>
    match v .src with
    | some (.bit b) => (.suffix, actions .pop .stay (.push (.bit b)) .stay .stay .stay)
    | some .last => (.restorePos, keep .last)
    | _ => (.done, idle)
  | .restorePos, v =>
    match v .oldPos with
    | some c => (.restorePos, actions .stay (.push c) .stay .pop .stay .stay)
    | none => (.start, idle)
  | .erasePos, v =>
    match v .pos with
    | some _ => (.erasePos, actions .stay .pop .stay .stay .stay .stay)
    | none => (.restoreSrc, idle)
  | .restoreSrc, v =>
    match v .oldSrc with
    | some c => (.restoreSrc, actions (.push c) .stay .pop .stay .stay .stay)
    | none => (.restoreOut, idle)
  | .restoreOut, v =>
    match v .reverseOut with
    | some c => (.restoreOut, actions .stay .stay .stay .stay .pop (.push c))
    | none => (.done, idle)
  | .done, _ => (.done, idle)

theorem stopped : Stopped rule .done := fun _ => rfl

end BitTape.Validate.ProjectTape
