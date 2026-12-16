module

public import BitTapeNatTrim
public import BitTapeRecord

@[expose] public section

/-! The first operand advances one bit per round. The second operand
and the accumulator traverse and rewind together within that round. -/
namespace BitTape.Rect

inductive Stack where
  | left
  | right
  | leftBack
  | rightBack
  | acc
  | accBack
  | outBack
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.left,.right,.leftBack,.rightBack,.acc,.accBack,.outBack}
  complete i := by cases i <;> simp

inductive PC where
  | seed
  | rewindSeed
  | loop
  | add (enable carry first : Bool)
  | rewindPair
  | flush
  | restoreLeft
  | emit (skip : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x y l r u v o : List Cell) : Store Stack Cell
  | .left => x
  | .right => y
  | .leftBack => l
  | .rightBack => r
  | .acc => u
  | .accBack => v
  | .outBack => o

def setup (x y product : List Cell) := store x y [] [] product [] []

def actions (x y l r u v o : Cmd Cell) : Stack → Cmd Cell
  | .left => x
  | .right => y
  | .leftBack => l
  | .rightBack => r
  | .acc => u
  | .accBack => v
  | .outBack => o

def idle : Stack → Cmd Cell := fun _ => .stay

def rule (canonical : Bool) : Rule Stack Cell PC
  | .seed, v =>
    match v .right with
    | none => (.rewindSeed, idle)
    | some d => (.seed, actions .stay .pop .stay (.push d) (.push (.bit false)) .stay .stay)
  | .rewindSeed, v =>
    match v .rightBack with
    | none => (.loop, idle)
    | some d => (.rewindSeed, actions .stay (.push d) .stay .pop .stay .stay .stay)
  | .loop, v =>
    match v .left with
    | none => (.flush, idle)
    | some (.bit b) => (.add b false true, actions .pop .stay (.push (.bit b)) .stay .stay .stay .stay)
    | _ => (.done, idle)
  | .add enable carry first, v =>
    match v .acc, v .right with
    | some (.bit u), some (.bit y) =>
      let d := addDigit u (enable && y) carry
      if first then
        (.add enable d.2 false, actions .stay .pop .stay (.push (.bit y)) .pop .stay (.push (.bit d.1)))
      else
        (.add enable d.2 false, actions .stay .pop .stay (.push (.bit y)) .pop (.push (.bit d.1)) .stay)
    | none, none =>
      if first then (.rewindPair, actions .stay .stay .stay .stay .stay .stay (.push (.bit carry)))
      else (.rewindPair, actions .stay .stay .stay .stay .stay (.push (.bit carry)) .stay)
    | _, _ => (.done, idle)
  | .rewindPair, v =>
    match v .accBack, v .rightBack with
    | some u, some y => (.rewindPair, actions .stay (.push y) .stay .pop (.push u) .pop .stay)
    | none, none => (.loop, idle)
    | _, _ => (.done, idle)
  | .flush, v =>
    match v .acc with
    | none => (.restoreLeft, idle)
    | some d => (.flush, actions .stay .stay .stay .stay .pop .stay (.push d))
  | .restoreLeft, v =>
    match v .leftBack with
    | none => (.emit canonical, idle)
    | some d => (.restoreLeft, actions (.push d) .stay .pop .stay .stay .stay .stay)
  | .emit skip, v =>
    match v .outBack with
    | none => (.done, idle)
    | some (.bit false) =>
      if skip then (.emit true, actions .stay .stay .stay .stay .stay .stay .pop)
      else (.emit false, actions .stay .stay .stay .stay (.push (.bit false)) .stay .pop)
    | some d => (.emit false, actions .stay .stay .stay .stay (.push d) .stay .pop)
  | .done, _ => (.done, idle)

theorem stopped (canonical : Bool) : Stopped (rule canonical) .done := fun _ => rfl

end BitTape.Rect
