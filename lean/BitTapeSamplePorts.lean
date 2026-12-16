module

public import BitTapeAdvancePorts
public import BitTapeDotPorts

@[expose] public section

/-! Place the observation rule over the same working tapes as the
scaled pair. The three extra tapes hold static observation masks, a
zero template, and the observations collected so far. -/
namespace BitTape.Sample
set_option synthInstance.maxSize 1024
abbrev L := List Cell

inductive Stack where
  | fwEdge | fwZero | fwMasks | bwEdge | bwZero | bwMasks | vector | middle | product | a | b | c | reader | zero | out
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.fwEdge,.fwZero,.fwMasks,.bwEdge,.bwZero,.bwMasks,.vector,.middle,.product,.a,.b,.c,.reader,.zero,.out},by intro i; cases i <;> simp⟩

structure Prepared where
  table : Advance.Prepared
  masks : L
  zero : L

def store (p : Prepared) (x y : L) : Store Stack Cell
  | .fwEdge => Advance.setup p.table x .fwEdge
  | .fwZero => Advance.setup p.table x .fwZero
  | .fwMasks => Advance.setup p.table x .fwMasks
  | .bwEdge => Advance.setup p.table x .bwEdge
  | .bwZero => Advance.setup p.table x .bwZero
  | .bwMasks => Advance.setup p.table x .bwMasks
  | .vector => Advance.setup p.table x .vector
  | .middle => Advance.setup p.table x .middle
  | .product => Advance.setup p.table x .product
  | .a => Advance.setup p.table x .a
  | .b => Advance.setup p.table x .b
  | .c => Advance.setup p.table x .c
  | .reader => p.masks
  | .zero => p.zero
  | .out => y

def advancePort : Ports Advance.Stack Stack where
  slot
    | .fwEdge => .fwEdge
    | .fwZero => .fwZero
    | .fwMasks => .fwMasks
    | .bwEdge => .bwEdge
    | .bwZero => .bwZero
    | .bwMasks => .bwMasks
    | .vector => .vector
    | .middle => .middle
    | .product => .product
    | .a => .a
    | .b => .b
    | .c => .c
  owner
    | .fwEdge => some (.fwEdge)
    | .fwZero => some (.fwZero)
    | .fwMasks => some (.fwMasks)
    | .bwEdge => some (.bwEdge)
    | .bwZero => some (.bwZero)
    | .bwMasks => some (.bwMasks)
    | .vector => some (.vector)
    | .middle => some (.middle)
    | .product => some (.product)
    | .a => some (.a)
    | .b => some (.b)
    | .c => some (.c)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

def readPort : Ports Dot.Stack Stack where
  slot
    | none => .out
    | some none => .zero
    | some (some .rows) => .vector
    | some (some .masks) => .reader
    | some (some .oldRows) => .a
    | some (some .oldMasks) => .b
    | some (some .buffer) => .c
    | some (some .result) => .product
  owner
    | .out => some none
    | .zero => some (some none)
    | .vector => some (some (some .rows))
    | .reader => some (some (some .masks))
    | .a => some (some (some .oldRows))
    | .b => some (some (some .oldMasks))
    | .c => some (some (some .buffer))
    | .product => some (some (some .result))
    | _ => none
  own := by
    rintro (_|(_|j))
    · rfl
    · rfl
    · cases j <;> rfl
  unique := by
    rintro i (_|(_|j)) h
    · cases i <;> first | rfl | cases h
    · cases i <;> first | rfl | cases h
    · cases i <;> cases j <;> first | rfl | cases h

theorem read_store (p : Prepared) (x y : L) :
    readPort.put (store p [] []) (Dot.setup x p.masks p.zero y) = store p x y := by
  funext i; cases i <;> rfl

theorem advance_store (p : Prepared) (x y : L) :
    advancePort.put (store p [] y) (Advance.setup p.table x) = store p x y := by
  funext i; cases i <;> rfl

abbrev PC := Dot.PC ⊕ Advance.PC
def start : PC := .inl Dot.start
def done : PC := .inr Advance.done
def rule : Rule Stack Cell PC :=
  chain (readPort.wire Dot.rule) Dot.done (advancePort.wire Advance.rule) Advance.start

theorem stopped : Stopped rule done := chain_stopped _ _ _ (advancePort.stopped Advance.stopped)

theorem follow (p : Prepared) (x y z d : L) {a b : ℕ}
    (obs : Runs Dot.rule Dot.start (Dot.setup x p.masks p.zero y)
      Dot.done (Dot.setup x p.masks p.zero d) a)
    (step : Runs Advance.rule Advance.start (Advance.setup p.table x)
      Advance.done (Advance.setup p.table z) b) :
    Runs rule start (store p x y) done (store p z d) (a+1+b) := by
  have r := obs.wire readPort (store p [] [])
  have t := step.wire advancePort (store p [] d)
  simp only [read_store] at r
  simp only [advance_store] at t
  exact r.follow (readPort.stopped Dot.stopped) t

end BitTape.Sample
#print axioms BitTape.Sample.follow
