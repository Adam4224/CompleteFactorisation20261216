module

public import BitTapeCompact

@[expose] public section

/-! Calling convention for one node of the factor tree.
The source is preserved. Empty child tapes signal a prime leaf. -/
namespace BitTape.DFS
open Compact (bin)
abbrev L := List Cell
abbrev Reply := Option (ℕ × ℕ)

inductive Port where
  | input | left | right
  deriving DecidableEq
instance : Fintype Port := ⟨{.input,.left,.right},by intro i;cases i <;> simp⟩

def setup (x a b : L) : Store Port Cell
  | .input => x
  | .left => a
  | .right => b

def source (n : ℕ) := setup (bin n) [] []
def result (n : ℕ) : Reply → Store Port Cell
  | none => source n
  | some (a,b) => setup (bin n) (bin a) (bin b)

def Correct (n : ℕ) : Reply → Prop
  | none => n.Prime
  | some (a,b) => 1<a ∧ 1<b ∧ a*b=n

abbrev Node := Draw.Block Port

def start (n : ℕ) : Store Bool Cell := fun i => if i then [] else bin n
def finish (n : ℕ) (y : L) : Store Bool Cell := fun i => if i then y else bin n

end BitTape.DFS
