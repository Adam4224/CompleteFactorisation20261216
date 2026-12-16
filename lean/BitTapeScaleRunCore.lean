module

public import BitTapeRecord

@[expose] public section

/-! Row-specific binary scaling. A mask ends with last, a block of
masks with mark. Repeated dot products use the separator at the end
of the current row header as their rewind boundary. -/
namespace BitTape.ScaleRun
set_option autoImplicit false
set_option maxRecDepth 4096


abbrev Block := List (List Bool)
def maskRow (m : List Bool) := bits m ++ [Cell.last]
def masks (ms : Block) := ms.flatMap maskRow ++ [Cell.mark]

theorem masks_cons (m : List Bool) (ms : Block) :
    masks (m::ms) = maskRow m ++ masks ms := by
  simp only [masks,List.flatMap_cons,List.append_assoc]

inductive Stack where
  | rows | masks | oldRows | oldMasks | buffer | result
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.rows,.masks,.oldRows,.oldMasks,.buffer,.result}, by intro i; cases i <;> simp⟩

def bank (x m a b o y : List Cell) : Store Stack Cell
  | .rows => x
  | .masks => m
  | .oldRows => a
  | .oldMasks => b
  | .buffer => o
  | .result => y

def setup (x m y : List Cell) := bank x m [] [] [] y

def write (x m a b o y : Cmd Cell) : Stack → Cmd Cell
  | .rows => x
  | .masks => m
  | .oldRows => a
  | .oldMasks => b
  | .buffer => o
  | .result => y

inductive State where
  | start | header | select
  | dot (acc : Bool)
  | restore | finish
  | rewindRows | rewindMasks | rewindBuffer
  | done
  deriving Fintype, DecidableEq, Repr

def idle : Stack → Cmd Cell := fun _ => .stay
def transfer (u : Cell) (c : Cmd Cell) := write .pop .stay (.push u) .stay c .stay
def back (u : Cell) := write (.push u) .stay .pop .stay .stay .stay

def rule : Rule Stack Cell State
  | .start, h =>
    match h .rows with
    | some .mark => (.header,transfer .mark (.push .mark))
    | _ => (.rewindRows,idle)
  | .header, h =>
    match h .rows with
    | some (.bit d) => (.header,transfer (.bit d) (.push (.bit d)))
    | some .sep => (.select,transfer .sep (.push .sep))
    | _ => (.done,idle)
  | .select, h =>
    match h .masks with
    | some .mark => (.finish,write .stay .pop .stay (.push .mark) .stay .stay)
    | some _ => (.dot false,idle)
    | none => (.done,idle)
  | .dot acc, h =>
    match h .rows, h .masks with
    | some (.bit x), some (.bit m) =>
      (.dot (acc ^^ (m && x)),write .pop .pop (.push (.bit x)) (.push (.bit m)) .stay .stay)
    | some .last, some .last =>
      (.restore,write .stay .pop .stay (.push .last) (.push (.bit acc)) .stay)
    | _, _ => (.done,idle)
  | .restore, h =>
    match h .oldRows with
    | some (.bit d) => (.restore,back (.bit d))
    | some .sep => (.select,idle)
    | _ => (.done,idle)
  | .finish, h =>
    match h .rows with
    | some (.bit d) => (.finish,transfer (.bit d) .stay)
    | some .last => (.start,transfer .last (.push .last))
    | _ => (.done,idle)
  | .rewindRows, h =>
    match h .oldRows with
    | none => (.rewindMasks,idle)
    | some u => (.rewindRows,back u)
  | .rewindMasks, h =>
    match h .oldMasks with
    | none => (.rewindBuffer,idle)
    | some u => (.rewindMasks,write .stay (.push u) .stay .pop .stay .stay)
  | .rewindBuffer, h =>
    match h .buffer with
    | none => (.done,idle)
    | some u => (.rewindBuffer,write .stay .stay .stay .stay .pop (.push u))
  | .done, _ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl

end BitTape.ScaleRun
