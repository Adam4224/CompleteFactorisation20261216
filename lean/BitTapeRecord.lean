module

public import BitTapeStack
public import Mathlib.Data.List.Sort

@[expose] public section

/-! Layout shared by digital sorting, indexed joins and sparse products.
A key's unprocessed suffix runs low bit first. Each pass transfers its
next bit across the marker. The final key runs high bit first. -/
namespace BitTape

inductive Cell where
  | bit (b : Bool)
  | mark
  | sep
  | last
  deriving Fintype, DecidableEq, Repr

abbrev Row := ℕ × List Bool

def bits (bs : List Bool) := bs.map Cell.bit

def digits (k d : ℕ) : ℕ → List Bool
  | 0 => []
  | r+1 => k.testBit d :: digits k (d+1) r

def low (k w : ℕ) := digits k 0 w
def high (k w : ℕ) := (low k w).reverse

def pack (todo done data : List Bool) : List Cell :=
  bits todo ++ .mark :: (bits done ++ .sep :: (bits data ++ [.last]))

def stage (d r : ℕ) (x : Row) : List Cell :=
  pack (digits x.1 d r) (high x.1 d) x.2

def incoming (w : ℕ) (x : Row) := stage 0 w x
def ready (w : ℕ) (x : Row) := stage w 0 x

def block (d r : ℕ) (xs : List Row) := xs.flatMap (stage d r)
def input (w : ℕ) (xs : List Row) := block 0 w xs
def output (w : ℕ) (xs : List Row) := block w 0 xs

def bucket {V : Type} (d : ℕ) (xs : List (ℕ × V)) :=
  xs.filter (fun x => !x.1.testBit d) ++ xs.filter (fun x => x.1.testBit d)

def radix {V : Type} : ℕ → List (ℕ × V) → List (ℕ × V)
  | 0, xs => xs
  | d+1, xs => bucket d (radix d xs)

@[simp] theorem digits_length (k d r : ℕ) : (digits k d r).length = r := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih => simp [digits, ih]

theorem digits_snoc (k d r : ℕ) :
    digits k d (r+1) = digits k d r ++ [k.testBit (d+r)] := by
  induction r generalizing d with
  | zero => rfl
  | succ r ih =>
    change k.testBit d :: digits k (d+1) (r+1) =
      k.testBit d :: (digits k (d+1) r ++ [k.testBit (d+(r+1))])
    rw [ih,show d+1+r=d+(r+1) by omega]

theorem high_succ (k d : ℕ) : high k (d+1) = k.testBit d :: high k d := by
  simp [high,low,digits_snoc]

@[simp] theorem length_stage (d r : ℕ) (x : Row) :
    (stage d r x).length = r+d+x.2.length+3 := by
  simp [stage,pack,bits,high,low]
  omega

end BitTape
