module

public import BitTapeFieldMul
public import BitTapeReplayWhile

@[expose] public section

/-! Stream a fixed scalar over an unkeyed polynomial. Exactly one word
of the right operand is mounted at a time. -/
namespace BitTape.FieldScale
open BitTape.Field (word poly literal)
open SparseRecoveryCodec (Code PolyTape)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open SparseSequentialBits (prod)
set_option maxRecDepth 14000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000

inductive Extra where
  | src | save | tmp | acc | dst
  deriving DecidableEq
instance : Fintype Extra := ⟨{.src,.save,.tmp,.acc,.dst},by intro i; cases i <;> simp⟩

abbrev Stack := FieldMul.Stack ⊕ Extra
abbrev L := List Cell
inductive Phase where
  | read | turn | collect | restore | unwind | done
  deriving DecidableEq
instance : Fintype Phase := ⟨{.read,.turn,.collect,.restore,.unwind,.done},by intro i; cases i <;> simp⟩

def bank (f a b y s r t z o : L) : Store Stack Cell
  | .inl i => FieldMul.setup f a b y i
  | .inr .src => s
  | .inr .save => r
  | .inr .tmp => t
  | .inr .acc => z
  | .inr .dst => o

def frame (f a s r z : L) := bank f a [] [] s r [] z []
def setup (f a s o : L) := bank f a [] [] s [] [] [] o

def wires : Ports FieldMul.Stack Stack where
  slot := .inl
  owner
    | .inl i => some i
    | .inr _ => none
  own _ := rfl
  unique := by
    rintro (j|j) i h
    · exact congrArg Sum.inl (Option.some.inj h.symm)
    · contradiction

theorem put_mul (f a b y s r z : L) :
    wires.put (frame f a s r z) (FieldMul.setup f a b y) = bank f a b y s r [] z [] := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def idle : Stack → Cmd Cell := fun _=>.stay

def take (c : Cell) : Stack → Cmd Cell
  | .inr .src => .pop
  | .inr .save | .inr .tmp => .push c
  | _ => .stay

def turn (c : Cell) : Stack → Cmd Cell
  | .inr .tmp => .pop
  | .inl .right => .push c
  | _ => .stay

def write (c : Cell) : Stack → Cmd Cell
  | .inl .right | .inl .dst => .pop
  | .inr .acc => .push c
  | _ => .stay

def move (c : Cell) (a b : Extra) : Stack → Cmd Cell
  | .inr i => if i=a then .pop else if i=b then .push c else .stay
  | _ => .stay

def phase : Rule Stack Cell Phase
  | .read,h =>
    match h (.inr .src) with
    | some .last => (.turn,take .last)
    | some c => (.read,take c)
    | none => (.done,idle)
  | .turn,h =>
    match h (.inr .tmp) with
    | some c => (.turn,turn c)
    | none => (.done,idle)
  | .collect,h =>
    match h (.inl .dst) with
    | some c => (.collect,write c)
    | none => (.done,idle)
  | .restore,h =>
    match h (.inr .save) with
    | some c => (.restore,move c .save .src)
    | none => (.unwind,idle)
  | .unwind,h =>
    match h (.inr .acc) with
    | some c => (.unwind,move c .acc .dst)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem phase_stopped : Stopped phase .done := fun _=>rfl

abbrev Body := (Phase ⊕ FieldMul.PC) ⊕ Phase
def first : Body := .inl (.inl .read)
def last : Body := .inr .done
def body : Rule Stack Cell Body :=
  chain (chain phase .done (wires.wire FieldMul.rule) FieldMul.start)
    (.inr FieldMul.done) phase .collect
theorem body_stopped : Stopped body last := chain_stopped _ _ _ phase_stopped

abbrev PC := Replay.While.PC Body ⊕ Phase
def start : PC := .inl Replay.While.start
def done : PC := .inr .done
def loop := Replay.While.rule (.inr .src) body first last
def rule : Rule Stack Cell PC := chain loop Replay.While.done phase .restore
theorem stopped : Stopped rule done := chain_stopped _ _ _ phase_stopped

def price (k n : ℕ) := (n+1)*(1200*(k+1)^3)

end BitTape.FieldScale
