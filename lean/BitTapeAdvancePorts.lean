module

public import BitTapeHalfPorts

@[expose] public section

/-! Store both preprocessed orientations. Switch input and result
ports at the midpoint so each complete step is an in-place update. -/
namespace BitTape.Advance
abbrev L := List Cell
inductive Stack where
  | fwEdge | fwZero | fwMasks | bwEdge | bwZero | bwMasks | vector | middle | product | a | b | c
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.fwEdge,.fwZero,.fwMasks,.bwEdge,.bwZero,.bwMasks,.vector,.middle,.product,.a,.b,.c},by intro i; cases i <;> simp⟩

structure Prepared where
  fe : L
  fz : L
  fd : L
  be : L
  bz : L
  bd : L

def bank (p : Prepared) (x y : L) : Store Stack Cell
  | .fwEdge => p.fe
  | .fwZero => p.fz
  | .fwMasks => p.fd
  | .bwEdge => p.be
  | .bwZero => p.bz
  | .bwMasks => p.bd
  | .vector => x
  | .middle => y
  | _ => []

def setup (p : Prepared) (x : L) := bank p x []

def firstPorts : Ports Half.Stack Stack where
  slot
    | .edge => .bwEdge
    | .zero => .bwZero
    | .masks => .bwMasks
    | .source => .vector
    | .product => .product
    | .result => .middle
    | .a => .a
    | .b => .b
    | .c => .c
  owner
    | .bwEdge => some (.edge)
    | .bwZero => some (.zero)
    | .bwMasks => some (.masks)
    | .vector => some (.source)
    | .product => some (.product)
    | .middle => some (.result)
    | .a => some (.a)
    | .b => some (.b)
    | .c => some (.c)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

def secondPorts : Ports Half.Stack Stack where
  slot
    | .edge => .fwEdge
    | .zero => .fwZero
    | .masks => .fwMasks
    | .source => .middle
    | .product => .product
    | .result => .vector
    | .a => .a
    | .b => .b
    | .c => .c
  owner
    | .fwEdge => some (.edge)
    | .fwZero => some (.zero)
    | .fwMasks => some (.masks)
    | .middle => some (.source)
    | .product => some (.product)
    | .vector => some (.result)
    | .a => some (.a)
    | .b => some (.b)
    | .c => some (.c)
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by
    intro j i h
    cases j <;> cases i <;> first | rfl | cases h

theorem first_store (p : Prepared) (x y : L) :
    firstPorts.put (setup p []) (Half.store p.be p.bz p.bd x [] y) = bank p x y := by
  funext i; cases i <;> rfl

theorem second_store (p : Prepared) (x y : L) :
    secondPorts.put (setup p []) (Half.store p.fe p.fz p.fd y [] x) = bank p x y := by
  funext i; cases i <;> rfl

abbrev PC := Half.PC ⊕ Half.PC
def start : PC := .inl Half.start
def done : PC := .inr Half.done
def rule : Rule Stack Cell PC :=
  chain (firstPorts.wire Half.rule) Half.done (secondPorts.wire Half.rule) Half.start

theorem stopped : Stopped rule done := chain_stopped _ _ _ (secondPorts.stopped Half.stopped)

theorem follow (p : Prepared) (x y z : L) {a b : ℕ}
    (back : Runs Half.rule Half.start (Half.store p.be p.bz p.bd x [] [])
      Half.done (Half.store p.be p.bz p.bd [] [] y) a)
    (front : Runs Half.rule Half.start (Half.store p.fe p.fz p.fd y [] [])
      Half.done (Half.store p.fe p.fz p.fd [] [] z) b) :
    Runs rule start (setup p x) done (setup p z) (a+1+b) := by
  have g := back.wire firstPorts (setup p [])
  have h := front.wire secondPorts (setup p [])
  simp only [first_store] at g
  simp only [second_store] at h
  exact g.follow (firstPorts.stopped Half.stopped) h

end BitTape.Advance
#print axioms BitTape.Advance.follow
