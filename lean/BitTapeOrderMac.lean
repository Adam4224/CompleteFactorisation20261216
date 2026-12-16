module

public import BitTapeOrderAdd
public import BitTapeModMount
public import BitTapeMove

@[expose] public section

/-! One coefficient product followed by accumulation. The product is
private and erased after the signed addition. -/
namespace BitTape.Order.Mac
open BitTape.Order.Add (term term_length)
open BitTape.Mod.Mount (hide hide_exec)

inductive Port where
  | x | y | z | out
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.y,.z,.out}
  complete i := by cases i <;> simp

def bank (x y z out : List Cell) : Store Port Cell
  | .x => x
  | .y => y
  | .z => z
  | .out => out

abbrev Wide := Port ⊕ Unit

private def store (x y z out p : List Cell) : Store Wide Cell
  | .inl i => bank x y z out i
  | .inr _ => p

private theorem fill (x y z out : List Cell) :
    store x y z out [] = Block.fill Unit (bank x y z out) := by
  funext i
  cases i <;> rfl

def mulLink : Link Add.Port Wide where
  toSlot
    | .x => some (.inl .x)
    | .y => some (.inl .y)
    | .out => some (.inr ())
  fromSlot
    | .inl .x => some .x
    | .inl .y => some .y
    | .inr _ => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) j h
    · cases i <;> cases h <;> rfl
    · cases i; cases h; rfl

def addLink : Link Add.Port Wide where
  toSlot
    | .x => some (.inr ())
    | .y => some (.inl .z)
    | .out => some (.inl .out)
  fromSlot
    | .inr _ => some .x
    | .inl .z => some .y
    | .inl .out => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) j h
    · cases i <;> cases h <;> rfl
    · cases i; cases h; rfl

def multiply := mulLink.subcall Mul.block
def sum := addLink.subcall Add.block
def discard := Block.clear (Sum.inr () : Wide)

def inner := multiply.seq (sum.seq discard)

def block : Block Port := hide inner

def actualPrice (x y z : ℤ) : ℕ :=
  Mul.price x.natAbs.size y.natAbs.size + Add.price (x*y).natAbs.size z.natAbs.size + (x*y).natAbs.size+5

def price (a b c : ℕ) : ℕ := Mul.price a b+Add.price (a+b) c+a+b+5

theorem exec_exact (x y z : ℤ) :
    block.Exec (bank (term x) (term y) (term z) []) (bank (term x) (term y) (term z) (term (x*y+z)))
      (actualPrice x y z) := by
  let a := term x
  let b := term y
  let d := term z
  let p := term (x*y)
  let q := term (x*y+z)
  have h : multiply.Exec (store a b d [] []) (store a b d [] p) (Mul.price x.natAbs.size y.natAbs.size) := by
    apply mulLink.subrun (Mul.exec x y)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h <;> first | rfl | cases h
  have g : sum.Exec (store a b d [] p) (store a b d q p) (Add.price (x*y).natAbs.size z.natAbs.size) := by
    apply addLink.subrun (Add.exec (x*y) z)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h <;> cases i <;> first | rfl | cases h
  have clean : discard.Exec (store a b d q p) (store a b d q []) (p.length+2) :=
    Block.clear_exec (Sum.inr () : Wide) rfl rfl (by
      rintro (i|i) h
      · rfl
      · cases i; exact (h rfl).elim)
  apply hide_exec (P:=inner)
  rw [←fill,←fill]
  refine (h.seq (g.seq clean)).mono ?_
  simp only [p,term_length,actualPrice]
  omega

theorem product_width (x y : ℤ) : (x*y).natAbs.size≤x.natAbs.size+y.natAbs.size := by
  rw [Int.natAbs_mul]
  apply Nat.size_le.mpr
  rw [pow_add]
  have a := Nat.lt_size_self x.natAbs
  have b := Nat.lt_size_self y.natAbs
  exact (Nat.mul_le_mul_left x.natAbs b.le).trans_lt
    (Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (by decide)))

theorem exec (x y z : ℤ) :
    block.Exec (bank (term x) (term y) (term z) []) (bank (term x) (term y) (term z) (term (x*y+z)))
      (price x.natAbs.size y.natAbs.size z.natAbs.size) := by
  refine (exec_exact x y z).mono ?_
  have p := product_width x y
  unfold price actualPrice Add.price
  omega

theorem price_le (a b c : ℕ) : 2*price a b c≤46*(a+1)*(b+1)+8*c := by
  unfold price Mul.price Rect.Signed.price Rect.price Add.price
  ring_nf
  omega

theorem clock_bound (clock : ℕ) (x y z : ℤ) :
    2*actualPrice x y z≤BitPublicOrderClock.mulTicks clock x y+BitPublicOrderClock.addTicks clock (x*y) z := by
  have mul := Mul.price_le clock x y
  unfold actualPrice Add.price BitPublicOrderClock.addTicks BitPublicOrderClock.width
  ring_nf
  omega

theorem paid (clock : ℕ) (x y z : ℤ) :
    block.Paid (bank (term x) (term y) (term z) [])
      (bank (term x) (term y) (term z) (term (BitPublicOrderClock.signedProduct x y+z)))
      (BitPublicOrderClock.mulTicks clock x y+BitPublicOrderClock.addTicks clock (x*y) z) := by
  rw [BitPublicOrderClock.signed_value]
  intro p stream
  exact (((exec_exact x y z).toMachine block.stopped p stream).mono (clock_bound clock x y z)).halts
    (by simp [compile,enter])

end BitTape.Order.Mac
#print axioms BitTape.Order.Mac.paid
