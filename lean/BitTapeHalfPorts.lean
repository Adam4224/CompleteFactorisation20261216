module

public import BitTapePassPorts
public import BitTapeScaleRunCore
public import BitTapeErase

@[expose] public section

/-! Allocate a product, a row-dependent diagonal multiplier and two
clearing loops on nine tapes. The three work tapes are shared. -/
namespace BitTape.Half
abbrev L := List Cell

inductive Stack where
  | edge | zero | masks | source | product | result | a | b | c
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.edge,.zero,.masks,.source,.product,.result,.a,.b,.c},by intro i; cases i <;> simp⟩

def store (e z d x u y : L) : Store Stack Cell
  | .edge => e
  | .zero => z
  | .masks => d
  | .source => x
  | .product => u
  | .result => y
  | _ => []

def passPort : Ports Pass.Stack Stack where
  slot
    | none => .zero
    | some .edges => .edge
    | some .values => .source
    | some .oldEdges => .a
    | some .oldValues => .b
    | some .buffer => .c
    | some .result => .product
  owner
    | .zero => some (none)
    | .edge => some (some .edges)
    | .source => some (some .values)
    | .a => some (some .oldEdges)
    | .b => some (some .oldValues)
    | .c => some (some .buffer)
    | .product => some (some .result)
    | _ => none
  own := by rintro (_|j)
            · rfl
            · cases j <;> rfl
  unique := by
    rintro j (_|i) h
    · cases j <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

def scalePort : Ports ScaleRun.Stack Stack where
  slot
    | .rows => .product
    | .masks => .masks
    | .oldRows => .a
    | .oldMasks => .b
    | .buffer => .c
    | .result => .result
  owner
    | .product => some (.rows)
    | .masks => some (.masks)
    | .a => some (.oldRows)
    | .b => some (.oldMasks)
    | .c => some (.buffer)
    | .result => some (.result)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

def clearPort : Ports Bool Stack where
  slot i := if i then .product else .source
  owner
    | .source => some false
    | .product => some true
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro j i h; cases j <;> cases i <;> first | rfl | cases h

theorem pass_store (e z d x u : L) :
    passPort.put (store e z d x [] []) (Pass.store e x z u) = store e z d x u [] := by
  funext i; cases i <;> rfl

theorem scale_store (e z d x u y : L) :
    scalePort.put (store e z d x [] []) (ScaleRun.setup u d y) = store e z d x u y := by
  funext i; cases i <;> rfl

theorem clear_store (e z d x u y : L) :
    clearPort.put (store e z d [] [] y) (Erase.store x u) = store e z d x u y := by
  funext i; cases i <;> rfl

abbrev PC := Pass.PC ⊕ (ScaleRun.State ⊕ Erase.PC)
def start : PC := .inl Pass.start
def done : PC := .inr (.inr .done)
def finish := chain (scalePort.wire ScaleRun.rule) .done (clearPort.wire Erase.rule) .left
def rule : Rule Stack Cell PC := chain (passPort.wire Pass.rule) Pass.done finish (.inl .start)
theorem finished : Stopped finish (.inr .done) := chain_stopped _ _ _ (clearPort.stopped Erase.stopped)
theorem stopped : Stopped rule done := chain_stopped _ _ _ finished

end BitTape.Half
#print axioms BitTape.Half.stopped
