module

public import BitTapeMerge
public import BitTapeRadix
public import BitTapePorts
public import BitTapeChain
public import BitTapeErase

@[expose] public section

/-! Both sorts share the two merge-history tapes. The retained table
remains on its original tape through both sorts and request cleanup. -/
namespace BitTape.Lookup

abbrev Stack := Merge.Stack
abbrev store := Merge.setup

def requestPort : Ports StableRadix.Stack Stack where
  slot
    | .src => .edges
    | .zero => .oldEdges
    | .one => .oldValues
  owner
    | .edges => some .src
    | .oldEdges => some .zero
    | .oldValues => some .one
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j; cases i <;> cases j <;> exact fun h => by first | rfl | cases h

def answerPort : Ports StableRadix.Stack Stack where
  slot
    | .src => .result
    | .zero => .oldEdges
    | .one => .oldValues
  owner
    | .result => some .src
    | .oldEdges => some .zero
    | .oldValues => some .one
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j; cases i <;> cases j <;> exact fun h => by first | rfl | cases h

def erasePort : Ports Bool Stack where
  slot
    | false => .edges
    | true => .buffer
  owner
    | .edges => some false
    | .buffer => some true
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro i j; cases i <;> cases j <;> exact fun h => by first | rfl | cases h

theorem request_store (e x y : List Cell) :
    requestPort.put (store [] x y) (StableRadix.store e [] []) = store e x y := by
  funext i; cases i <;> rfl

theorem answer_store (e x y : List Cell) :
    answerPort.put (store e x []) (StableRadix.store y [] []) = store e x y := by
  funext i; cases i <;> rfl

theorem erase_store (e x y : List Cell) :
    erasePort.put (store [] x y) (Erase.store e []) = store e x y := by
  funext i; cases i <;> rfl

abbrev PC := StableRadix.PC ⊕ Merge.State ⊕ StableRadix.PC ⊕ Erase.PC

def start : PC := .inl .start

def done : PC := .inr (.inr (.inr .done))

def rule : Rule Stack Cell PC :=
  chain (requestPort.wire StableRadix.rule) .done
    (chain Merge.rule .done
      (chain (answerPort.wire StableRadix.rule) .done (erasePort.wire Erase.rule) .left)
      (.inl .start)) (.inl .start)

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (chain_stopped _ _ _ (erasePort.stopped Erase.stopped)))

end BitTape.Lookup
