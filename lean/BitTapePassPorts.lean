module

public import BitTapePorts
public import BitTapeChain
public import BitTapePad
public import BitTapeMergeCore
public import BitTapeRadixRule
public import BitTapeReduce

@[expose] public section

/-! Seven tapes for a sparse product. The support, vector and empty-row
skeleton are retained. The result and three scratch stacks are shared.
The type of the controller is independent of all dimensions. -/
namespace BitTape.Pass
abbrev Stack := Option Merge.Stack
abbrev L := List Cell

def store (e x z y : L) : Store Stack Cell
  | none => z
  | some i => Merge.setup e x y i

def joinPort : Ports Merge.Stack Stack where
  slot := some
  owner := id
  own _ := rfl
  unique _ _ h := h.symm

def padPort : Ports Pad.Stack Stack where
  slot
    | .src => some .result
    | .skeleton => none
    | .temp => some .oldEdges
    | .save => some .oldValues
  owner
    | some .result => some .src
    | none => some .skeleton
    | some .oldEdges => some .temp
    | some .oldValues => some .save
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by rintro (_|j) i <;> cases i <;> try cases j
               all_goals exact fun h => by first | rfl | cases h

def sortPort : Ports StableRadix.Stack Stack where
  slot
    | .src => some .result
    | .zero => some .oldEdges
    | .one => some .oldValues
  owner
    | some .result => some .src
    | some .oldEdges => some .zero
    | some .oldValues => some .one
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by rintro (_|j) i <;> cases i <;> try cases j
               all_goals exact fun h => by first | rfl | cases h

def sumPort : Ports Reduce.Stack Stack where
  slot
    | .main => some .result
    | .back => some .oldEdges
    | .temp => some .oldValues
    | .save => some .buffer
  owner
    | some .result => some .main
    | some .oldEdges => some .back
    | some .oldValues => some .temp
    | some .buffer => some .save
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by rintro (_|j) i <;> cases i <;> try cases j
               all_goals exact fun h => by first | rfl | cases h

theorem join_store (e x z y : L) :
    joinPort.put (store e x z []) (Merge.setup e x y) = store e x z y := by
  funext i
  cases i <;> rfl

theorem pad_store (e x z y : L) :
    padPort.put (store e x z []) (Pad.store y z [] []) = store e x z y := by
  funext i
  rcases i with _|j
  · rfl
  · cases j <;> rfl

theorem sort_store (e x z y : L) :
    sortPort.put (store e x z []) (StableRadix.store y [] []) = store e x z y := by
  funext i
  rcases i with _|j
  · rfl
  · cases j <;> rfl

theorem sum_store (e x z y : L) :
    sumPort.put (store e x z []) (Reduce.setup y) = store e x z y := by
  funext i
  rcases i with _|j
  · rfl
  · cases j <;> rfl

abbrev PC := (Merge.State ⊕ Pad.PC) ⊕ (StableRadix.PC ⊕ Reduce.PC)
def start : PC := .inl (.inl .start)
def done : PC := .inr (.inr .done)

def produce := chain (joinPort.wire Merge.rule) .done (padPort.wire Pad.rule) .start
def collect := chain (sortPort.wire StableRadix.rule) .done (sumPort.wire Reduce.rule) .start
def rule : Rule Stack Cell PC := chain produce (.inr .done) collect (.inl .start)

theorem produced : Stopped produce (.inr .done) :=
  chain_stopped _ _ _ (padPort.stopped Pad.stopped)
theorem collected : Stopped collect (.inr .done) :=
  chain_stopped _ _ _ (sumPort.stopped Reduce.stopped)
theorem stopped : Stopped rule done := chain_stopped _ _ _ collected

end BitTape.Pass
#print axioms BitTape.Pass.stopped
