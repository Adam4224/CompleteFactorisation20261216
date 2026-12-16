module

public import BitTapeFlowJump
public import BitTapeMove
public import BitXHeapRegs

@[expose] public section

/-! Local heap simulation. Each of three streams lists one value
per node in increasing logical-address order, including node zero.
The layout uses unary addresses only inside a bounded local arena. -/
namespace BitTape.Arena
open BitXHeap (Node Heap Program logical)
abbrev L := List Cell
variable {r l : ℕ}

inductive Slot where
  | tag | left | right
  deriving DecidableEq

instance : Fintype Slot :=
  ⟨{.tag,.left,.right},by intro i; cases i <;> simp⟩

def value (f : Slot) (v : Node ℕ) : ℕ :=
  match f with
  | .tag => v.bit.toNat
  | .left => v.link false
  | .right => v.link true

def side (b : Bool) : Slot := if b then .right else .left

theorem side_eq (b : Bool) (v : Node ℕ) : value (side b) v = v.link b := by cases b <;> rfl

def tally (n : ℕ) : L := List.replicate n .mark
def record (n : ℕ) : L := tally n ++ [.last]
def table (g : ℕ → ℕ) (t : ℕ) : L := (List.range (t+1)).flatMap (fun i => record (g i))

@[simp] theorem length_tally (n : ℕ) : (tally n).length=n := List.length_replicate
@[simp] theorem length_record (n : ℕ) : (record n).length=n+1 := by simp [record]

inductive Stack (r : ℕ) where
  | ptr (i : Fin r)
  | bit (i : Fin r)
  | mem (f : Slot)
  | top | flag | tmp | addr | data | emit | status | input | index
  deriving Fintype, DecidableEq

def bank (s : BitXHeap.State r l) (out : List Bool) : Store (Stack r) Cell
  | .ptr i => tally (s.ptr i)
  | .bit i => tally (s.bits i).toNat
  | .mem f => table (fun a => value f (s.mem a)) s.top
  | .top => tally s.top
  | .input => bits s.input
  | .emit => bits out
  | _ => []

def start (r : ℕ) (x y : List Bool) : Store (Stack r) Cell
  | .input => bits x
  | .index => bits y
  | _ => []

def changeAt (m : Store (Stack r) Cell) (i : Stack r) (xs : L) := Function.update m i xs

theorem changed (m : Store (Stack r) Cell) (i : Stack r) (xs : L) :
    changeAt m i xs i=xs := Function.update_self _ _ _

theorem other (m : Store (Stack r) Cell) {i j : Stack r} (ne : j ≠ i) (xs : L) :
    changeAt m i xs j=m j := Function.update_of_ne ne _ _

end BitTape.Arena
