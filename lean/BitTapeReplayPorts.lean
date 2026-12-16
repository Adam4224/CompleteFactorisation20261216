module

public import BitTapeReplayZero
public import BitTapeReplayWhile
public import BitTapeAdvance

@[expose] public section

/-! Fourteen tapes suffice. The two extra tapes hold coefficients
and the running sum. All other tapes are the existing advance frame. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16384

abbrev Stack := Option (Option Advance.Stack)
def store (p : Advance.Prepared) (x z c : L) : Store Stack Cell
  | none => c
  | some none => z
  | some (some i) => Advance.setup p x i

def setup (p : Advance.Prepared) (x c : L) := store p x [] c

def addPort : Ports Add.Stack Stack where
  slot
    | .x => some (some .vector)
    | .z => some none
    | .masks => none
    | .oldX => some (some .a)
    | .oldMasks => some (some .b)
    | .buffer => some (some .c)
  owner
    | some (some .vector) => some .x
    | some none => some .z
    | none => some .masks
    | some (some .a) => some .oldX
    | some (some .b) => some .oldMasks
    | some (some .c) => some .buffer
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (_|(_|j)) i h
    · cases i <;> first | rfl | cases h
    · cases i <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

def advPort : Ports Advance.Stack Stack where
  slot i := some (some i)
  owner
    | none => none
    | some i => i
  own _ := rfl
  unique := by
    rintro (_|j) i h
    · cases h
    · exact congrArg some h.symm

def framePort : Ports Frame.Stack Stack where
  slot
    | .x => some (some .vector)
    | .z => some none
    | .a => some (some .a)
    | .b => some (some .b)
  owner
    | some (some .vector) => some .x
    | some none => some .z
    | some (some .a) => some .a
    | some (some .b) => some .b
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (_|(_|j)) i h
    · cases h
    · cases i <;> first | rfl | cases h
    · cases j <;> cases i <;> first | rfl | cases h

theorem add_store (p : Advance.Prepared) (x z c : L) :
    addPort.put (setup p [] []) (Add.setup x z c) = store p x z c := by
  funext i
  rcases i with _|(_|j)
  · rfl
  · rfl
  · cases j <;> rfl

theorem adv_store (p : Advance.Prepared) (x z c : L) :
    advPort.put (store p [] z c) (Advance.setup p x) = store p x z c := by
  funext i
  rcases i with _|(_|j) <;> rfl

theorem frame_store (p : Advance.Prepared) (x z c : L) :
    framePort.put (setup p [] c) (Frame.setup x z) = store p x z c := by
  funext i
  rcases i with _|(_|j)
  · rfl
  · rfl
  · cases j <;> rfl

abbrev Step := Add.PC ⊕ Advance.PC
def next : Step := .inl .start
def endStep : Step := .inr Advance.done
def step : Rule Stack Cell Step :=
  chain (addPort.wire Add.rule) .done (advPort.wire Advance.rule) Advance.start
def loop : Rule Stack Cell (While.PC Step) := While.rule none step next endStep
def frame := framePort.wire Frame.rule
abbrev PC := Frame.PC ⊕ While.PC Step ⊕ Frame.PC
def start : PC := .inl .header
def done : PC := .inr (.inr .done)
def rule : Rule Stack Cell PC :=
  chain frame .done (chain loop While.done frame .wipe) (.inl While.start)

theorem step_stopped : Stopped step endStep :=
  chain_stopped _ _ _ (advPort.stopped Advance.stopped)

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (chain_stopped _ _ _ (framePort.stopped Frame.stopped))

def tick (a b m n w k : ℕ) := Add.price m w k+1+Advance.fee a b m n w k
def price (a b m n w k t : ℕ) := 4*(m*(w+k+3))+t*(tick a b m n w k+2)+7

theorem price_le (a b m n w k t : ℕ) :
    2*price a b m n w k t ≤ 260*(t+1)*(a+b+m+n+1)*(w+k+3)^2 := by
  unfold price tick Add.price Add.perRow Advance.fee Half.price
  ring_nf
  omega

end BitTape.Replay
#print axioms BitTape.Replay.stopped
#print axioms BitTape.Replay.price_le
