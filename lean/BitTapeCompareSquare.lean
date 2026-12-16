module

public import BitTapeCompareEqual

@[expose] public section

/-! Set out the two local square calculations. A copy of each base
is consumed after use and all private arithmetic work is cleared. -/
namespace BitTape.Compare.Square
open BitTape.Mod
open BitTape.Pick.Scalar (num)

inductive Work where
  | copy | left | right | guard
  deriving DecidableEq

instance : Fintype Work where
  elems := {.copy,.left,.right,.guard}
  complete i := by cases i <;> simp

abbrev Wide := Compare.Port ⊕ Work

def io (left right modulus factor status : List Cell) : Store Compare.Port Cell :=
  Compare.bank left right modulus factor status

structure Extra where
  copy : List Cell := []
  left : List Cell := []
  right : List Cell := []
  guard : List Cell := []

def bank (m : Store Compare.Port Cell) (e : Extra) : Store Wide Cell
  | .inl i => m i
  | .inr .copy => e.copy
  | .inr .left => e.left
  | .inr .right => e.right
  | .inr .guard => e.guard

theorem fill (m : Store Compare.Port Cell) : bank m {} = Block.fill Work m := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def side (right : Bool) : Compare.Port := if right then .right else .left
def dest (right : Bool) : Work := if right then .right else .left

def duplicate (right : Bool) := Block.copy (Sum.inl (side right)) (Sum.inr Work.copy) Sum.inl_ne_inr
def clear := Block.clear (Sum.inr Work.copy : Wide)

def squareLink (right : Bool) : Link Mul.Port Wide where
  toSlot
    | .x => some (.inl (side right))
    | .y => some (.inr .copy)
    | .modulus => some (.inl .modulus)
    | .r => some (.inr (dest right))
  fromSlot
    | .inl .modulus => some .modulus
    | .inl i => if i=side right then some .x else none
    | .inr .copy => some .y
    | .inr i => if i=dest right then some .r else none
  forward := by
    intro i j h
    cases i <;> cases h <;> cases right <;> rfl
  backward := by
    rintro (i|i) t h <;> cases i <;> cases right <;> cases h <;> rfl

def multiply (right : Bool) := (squareLink right).subcall Mul.block

def square (right : Bool) := (duplicate right).seq ((multiply right).seq clear)

def squarePrice (w : ℕ) : ℕ := Mul.price w w w+4*w+8

def squared (right : Bool) (e : Extra) (result : List Cell) : Extra :=
  if right then {e with right:=result} else {e with left:=result}

theorem square_exec {N w : ℕ} [NeZero N] (fit : N<2^w) (x : ZMod N) (right : Bool)
    (m : Store Compare.Port Cell) (e : Extra) (mn : m .modulus=num w N)
    (mx : m (side right)=num w x.val) (empty : e.copy=[])
    (vacant : bank m e (.inr (dest right)) = []) :
    (square right).Exec (bank m e) (bank m (squared right e (num w (x^2).val))) (squarePrice w) := by
  let a := num w x.val
  let t := num w (x^2).val
  let s := {e with copy:=a}
  let s' := squared right s t
  have copy : (duplicate right).Exec (bank m e) (bank m s) (3*a.length+4) :=
    Block.copy_exec (Sum.inl (side right)) (Sum.inr Work.copy) Sum.inl_ne_inr mx empty rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have value : x.val*x.val%N=(x^2).val := by
    rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,pow_two]
  have h := Mul.exec_nat (NeZero.pos N) fit (ZMod.val_lt x) (ZMod.val_lt x)
  rw [value] at h
  have h' : Mul.block.Exec (Mul.setup a a (num w N) [])
      (Mul.setup a a (num w N) t) (Mul.price w w w) := by simpa only [a,t,num,Update.low_eq] using h
  have mul : (multiply right).Exec (bank m s) (bank m s') (Mul.price w w w) := by
    apply (squareLink right).subrun h'
    · intro i
      cases i with
      | x => exact mx.symm
      | y => rfl
      | modulus => exact mn.symm
      | r => cases right <;> exact vacant.symm
    · intro i
      cases i with
      | x => exact mx.symm
      | y => cases right <;> rfl
      | modulus => exact mn.symm
      | r => cases right <;> rfl
    · rintro (i|i) g
      · rfl
      · cases right <;> cases i <;> first | rfl | cases g
  have finish : clear.Exec (bank m s') (bank m (squared right e t)) (a.length+2) :=
    Block.clear_exec (Sum.inr Work.copy) (by cases right <;> rfl) (by cases right <;> exact empty)
      (by rintro (i|i) h <;> cases right <;> cases i <;> first | rfl | exact (h rfl).elim)
  refine (copy.seq (mul.seq finish)).mono ?_
  simp only [squarePrice,a,Update.num_length]
  omega

end BitTape.Compare.Square
