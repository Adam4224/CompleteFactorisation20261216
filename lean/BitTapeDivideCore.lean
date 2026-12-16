module

public import BitTapeFieldScale
public import BitTapeFieldInverse
public import BitTapeDegreeFacts
public import BitTapePolyPlus
public import BitTapePad
public import BitSparseRecovery

@[expose] public section

/-! Registers for polynomial division. The two counter stacks track
remaining quotient positions and the next dividend index, respectively.
Arithmetic subroutines share twelve extra blank work tapes. -/
namespace BitTape.Divide

abbrev L := List Cell
inductive Reg where
  | f | a | b | q | r | p | den | inv | count | high | sel | c | t | u | tmp | save
  deriving DecidableEq

inductive Spare where
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9 | s10 | s11
  deriving DecidableEq

instance : Fintype Reg :=
  ⟨{.f,.a,.b,.q,.r,.p,.den,.inv,.count,.high,.sel,.c,.t,.u,.tmp,.save},
    by intro i;cases i <;> simp⟩
instance : Fintype Spare :=
  ⟨{.s0,.s1,.s2,.s3,.s4,.s5,.s6,.s7,.s8,.s9,.s10,.s11},
    by intro i;cases i <;> simp⟩

abbrev Stack := Reg ⊕ Spare

structure Mem where
  f : L := []
  a : L := []
  b : L := []
  q : L := []
  r : L := []
  p : L := []
  den : L := []
  inv : L := []
  count : L := []
  high : L := []
  sel : L := []
  c : L := []
  t : L := []
  u : L := []
  tmp : L := []
  save : L := []

def bank (m : Mem) : Store Stack Cell
  | .inl .f => m.f
  | .inl .a => m.a
  | .inl .b => m.b
  | .inl .q => m.q
  | .inl .r => m.r
  | .inl .p => m.p
  | .inl .den => m.den
  | .inl .inv => m.inv
  | .inl .count => m.count
  | .inl .high => m.high
  | .inl .sel => m.sel
  | .inl .c => m.c
  | .inl .t => m.t
  | .inl .u => m.u
  | .inl .tmp => m.tmp
  | .inl .save => m.save
  | .inr _ => []

def setup (f a b q r : L) := bank {f,a,b,q,r}
def marks (n : ℕ) : L := List.replicate n .mark
def idle : Stack → Cmd Cell := fun _=>.stay
def act (g : Reg → Cmd Cell) : Stack → Cmd Cell
  | .inl i => g i
  | .inr _ => .stay

def per (k n m : ℕ) := (n+m+1)*(20000*(k+1)^4)
def price (k n m q : ℕ) := (q+1)*per k n m

end BitTape.Divide
