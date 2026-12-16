module

public import BitTapeRectSigned
public import BitTapeSubcall

@[expose] public section

/-! Coefficient tapes use the common canonical signed magnitude. -/
namespace BitTape.Order

namespace Add
abbrev term := Rect.Signed.tape

inductive Port where
  | x | y | out
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.y,.out}
  complete i := by cases i <;> simp

def bank (x y out : List Cell) : Store Port Cell
  | .x => x
  | .y => y
  | .out => out

@[simp] theorem term_length (x : ℤ) : (term x).length = x.natAbs.size+1 := by
  simp [term,Rect.Signed.tape,Rect.nat,bits,Nat.add_comm]

end Add

namespace Mul
open Add (Port term bank)

def link : Link Rect.Stack Port where
  toSlot
    | .left => some .x
    | .right => some .y
    | .acc => some .out
    | _ => none
  fromSlot
    | .x => some .left
    | .y => some .right
    | .out => some .acc
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def block : Block Port := link.call Rect.Signed.rule .start .done Rect.Signed.stopped

def price (a b : ℕ) := Rect.Signed.price a b

theorem exec (x y : ℤ) :
    block.Exec (bank (term x) (term y) []) (bank (term x) (term y) (term (x*y)))
      (price x.natAbs.size y.natAbs.size) := by
  apply link.invoke Rect.Signed.stopped (Rect.Signed.runs x y)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

theorem price_le (clock : ℕ) (x y : ℤ) :
    2*price x.natAbs.size y.natAbs.size ≤ BitPublicOrderClock.mulTicks clock x y :=
  Rect.Signed.price_le clock x y

theorem paid (clock : ℕ) (x y : ℤ) :
    block.Paid (bank (term x) (term y) []) (bank (term x) (term y) (term (BitPublicOrderClock.signedProduct x y)))
      (BitPublicOrderClock.mulTicks clock x y) := by
  rw [BitPublicOrderClock.signed_value]
  intro p stream
  exact (((exec x y).toMachine block.stopped p stream).mono (price_le clock x y)).halts (by simp [compile,enter])

end Mul
end BitTape.Order
#print axioms BitTape.Order.Mul.paid
