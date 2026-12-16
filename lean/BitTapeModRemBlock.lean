module

public import BitTapeModRemainder
public import BitTapeModUpdate

@[expose] public section

/-! Named ports for a retained modulus and remainder operation. -/
namespace BitTape.Mod.Rem
open BitXHeap (encode rem value)
open BitTape.Pick.Scalar (num)

inductive Port where
  | x
  | d
  | r
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.d,.r}
  complete i := by cases i <;> simp

def bank (x d r : List Cell) : Store Port Cell
  | .x => x
  | .d => d
  | .r => r

def link : Link Verify.Stack Port where
  toSlot
    | .x => some .x
    | .d => some .d
    | .rem => some .r
    | _ => none
  fromSlot
    | .x => some .x
    | .d => some .d
    | .r => some .rem
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by intro i t h; cases i <;> cases h <;> rfl

def block : Block Port := link.call rule .numerator done stopped

theorem exec (x d : List Bool) :
    block.Exec (bank (bits x) (bits d) []) (bank (bits x) (bits d) (bits (rem d x)))
      (price x.length d.length) := by
  apply link.invoke stopped (runs x d)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

theorem result_eq {w N : ℕ} (x : List Bool) (pos : 0<N) (fit : N<2^w) :
    rem (low N w) x = low (value x%N) w := by
  have e : value (low N w)=N := by rw [Update.low_eq,BitXHeap.value_encode fit]
  have h := BitXHeap.rem_eq (low N w) x (by rw [e]; exact pos)
  have len : (low N w).length=w := by simp [low]
  calc
    rem (low N w) x = encode (rem (low N w) x).length (value (rem (low N w) x)) :=
      (BitXHeap.encode_value _).symm
    _ = low (value x%N) w := by rw [h.1,h.2,len,e,Update.low_eq]

theorem exec_value {w N : ℕ} (x : List Bool) (pos : 0<N) (fit : N<2^w) :
    block.Exec (bank (bits x) (num w N) []) (bank (bits x) (num w N) (num w (value x%N)))
      (price x.length w) := by
  have h := exec x (low N w)
  rw [result_eq x pos fit] at h
  simpa only [num,low,digits_length] using h

theorem exec_nat {u w N a : ℕ} (pos : 0<N) (fit : N<2^w) (bound : a<2^u) :
    block.Exec (bank (num u a) (num w N) []) (bank (num u a) (num w N) (num w (a%N)))
      (price u w) := by
  have h := exec_value (low a u) pos fit
  have eq : value (low a u)=a := by rw [Update.low_eq,BitXHeap.value_encode bound]
  rw [eq] at h
  simpa only [num,low,digits_length] using h

end BitTape.Mod.Rem
