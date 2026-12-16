module

public import BitTapeReplayPorts
public import BitTapeScaleMathPrepareRule

@[expose] public section

/-! During mask construction the advance and accumulator tapes other
than the original vector and retained support data are available for
scratch. One extra scratch tape completes the ten generator ports. -/
namespace BitTape.ReplayLoad
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 65536

abbrev L := List Cell

inductive Extra where
  | literal | poly | spare
  deriving DecidableEq, Repr

instance : Fintype Extra := ⟨{.literal,.poly,.spare},by intro i; cases i <;> simp⟩

abbrev Stack := Replay.Stack ⊕ Extra

def store (p : Advance.Prepared) (x f q c : L) : Store Stack Cell
  | .inl i => Replay.setup p x c i
  | .inr .literal => f
  | .inr .poly => q
  | .inr .spare => []

def setup (p : Advance.Prepared) (x f q : L) := store p x f q []

def loadPort : Ports MaskPrepare.Stack Stack where
  slot
    | none => .inr .literal
    | some .src => .inr .poly
    | some .mod => .inr .spare
    | some .srcRev => .inl (some none)
    | some .modRev => .inl (some (some .middle))
    | some .work => .inl (some (some .product))
    | some .tmp => .inl (some (some .a))
    | some .fuel => .inl (some (some .b))
    | some .acc => .inl (some (some .c))
    | some .dst => .inl none
  owner
    | .inr .literal => some none
    | .inr .poly => some (some .src)
    | .inr .spare => some (some .mod)
    | .inl (some none) => some (some .srcRev)
    | .inl (some (some .middle)) => some (some .modRev)
    | .inl (some (some .product)) => some (some .work)
    | .inl (some (some .a)) => some (some .tmp)
    | .inl (some (some .b)) => some (some .fuel)
    | .inl (some (some .c)) => some (some .acc)
    | .inl none => some (some .dst)
    | _ => none
  own := by
    rintro (_|i)
    · rfl
    · cases i <;> rfl
  unique := by
    rintro ((_ | (_ | i₁)) | b) (_ | i) h
    · cases h
    · cases i <;> first | rfl | cases h
    · cases h
    · cases i <;> first | rfl | cases h
    · cases i₁ <;> cases h
    · cases i₁ <;> cases i <;> first | rfl | cases h
    · cases b <;> first | rfl | cases h
    · cases b <;> cases i <;> first | rfl | cases h

def runPort : Ports Replay.Stack Stack where
  slot := .inl
  owner
    | .inl i => some i
    | .inr _ => none
  own _ := rfl
  unique := by
    rintro (j|j) i h
    · exact congrArg Sum.inl (Option.some.inj h).symm
    · cases h

theorem load_store (p : Advance.Prepared) (x f q c : L) :
    loadPort.put (setup p x f q) (MaskPrepare.setup q f c) = store p x f q c := by
  funext i
  rcases i with (_|(_|i₁))|b
  · rfl
  · rfl
  · cases i₁ <;> rfl
  · cases b <;> rfl

theorem run_store (p : Advance.Prepared) (x f q c : L) :
    runPort.put (setup p [] f q) (Replay.setup p x c) = store p x f q c := by
  funext i
  rcases i with i|j
  · rfl
  · cases j <;> rfl

abbrev PC := MaskPrepare.PC ⊕ Replay.PC
def start : PC := .inl MaskPrepare.start
def done : PC := .inr Replay.done
def rule : Rule Stack Cell PC :=
  chain (loadPort.wire MaskPrepare.rule) MaskPrepare.done (runPort.wire Replay.rule) Replay.start

theorem stopped : Stopped rule done :=
  chain_stopped _ _ _ (runPort.stopped Replay.stopped)

def price (a b m n w k t : ℕ) := MaskPrepare.price k t+1+Replay.price a b m n w k t

theorem price_le (a b m n w k t : ℕ) :
    2*price a b m n w k t ≤ 500*(t+1)*(a+b+m+n+1)*(w+k+3)^3 := by
  have le := Replay.price_le a b m n w k t
  unfold price MaskPrepare.price
  rw [Nat.mul_add 2 _ (Replay.price _ _ _ _ _ _ _)]
  apply (Nat.add_le_add_left le _).trans
  ring_nf
  omega

end BitTape.ReplayLoad
#print axioms BitTape.ReplayLoad.stopped
