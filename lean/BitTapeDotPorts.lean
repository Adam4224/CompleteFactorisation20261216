module

public import BitTapeDotRule
public import BitTapePorts
public import BitTapeChain

@[expose] public section

/-! The scaled product stream is consumed by XOR accumulation.
The original rows, multiplication masks and zero seed are retained. -/
namespace BitTape.Dot

abbrev Stack := Option (Option ScaleRun.Stack)
abbrev PC := ScaleRun.State ⊕ Sum.PC

def store (x masks z d y : Cells) : Store Stack Cell
  | none => d
  | some none => z
  | some (some i) => ScaleRun.setup x masks y i

def setup (x masks z d : Cells) := store x masks z d []

def scalePort : Ports ScaleRun.Stack Stack where
  slot i := some (some i)
  owner
    | none => none
    | some i => i
  own _ := rfl
  unique := by
    rintro (_|j) i h
    · cases h
    · exact congrArg some h.symm

def sumPort : Ports Sum.Stack Stack where
  slot
    | .src => some (some .result)
    | .acc => some (some .oldRows)
    | .rev => some (some .oldMasks)
    | .seed => some none
    | .dest => none
  owner
    | some (some .result) => some .src
    | some (some .oldRows) => some .acc
    | some (some .oldMasks) => some .rev
    | some none => some .seed
    | none => some .dest
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (_|(_|j)) i h
    · cases i <;> first | rfl | cases h
    · cases i <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

theorem scale_store (x masks z d y : Cells) :
    scalePort.put (setup x masks z d) (ScaleRun.setup x masks y) = store x masks z d y := by
  funext i
  rcases i with _|(_|j) <;> rfl

theorem sum_store (x masks z d y t : Cells) :
    sumPort.put (setup x masks z d) (Sum.setup y z t) = store x masks z t y := by
  funext i
  rcases i with _|(_|j)
  · rfl
  · rfl
  · cases j <;> rfl

def start : PC := .inl .start
def done : PC := .inr .done
def rule : Rule Stack Cell PC :=
  chain (scalePort.wire ScaleRun.rule) .done (sumPort.wire Sum.rule) .init

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (sumPort.stopped Sum.stopped)

end BitTape.Dot
#print axioms BitTape.Dot.stopped
