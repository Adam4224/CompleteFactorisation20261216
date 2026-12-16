module

public import BitTapeGcdMark
public import BitTapeSubcall
public import BitTapeMove

@[expose] public section

/-! One Euclidean replacement (a,b) ↦ (b % a,a), with each binary word
padded to the same width. The flag is recomputed at the new divisor. -/
namespace BitTape.Gcd
open BitTape.Pick.Scalar (num)
open BitTape.Mod

inductive Port where
  | small
  | large
  deriving DecidableEq

instance : Fintype Port where
  elems := {.small,.large}
  complete i := by cases i <;> simp

inductive Work where
  | rem
  | mark
  deriving DecidableEq

instance : Fintype Work where
  elems := {.rem,.mark}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

def setup (a b : List Cell) : Store Port Cell
  | .small => a
  | .large => b

def small : Wide := .inl .small
def large : Wide := .inl .large
def buf : Wide := .inr .rem
def flag : Wide := .inr .mark

def store (a b r f : List Cell) : Store Wide Cell
  | .inl i => setup a b i
  | .inr .rem => r
  | .inr .mark => f

theorem fill (a b : List Cell) : store a b [] [] = Block.fill Work (setup a b) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def testLink : Link Mark.Stack Wide where
  toSlot
    | .input => some small
    | .flag => some flag
    | _ => none
  fromSlot
    | .inl .small => some .input
    | .inr .mark => some .flag
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) t h <;> cases i <;> cases h <;> rfl

def remLink : Link Rem.Port Wide where
  toSlot
    | .x => some large
    | .d => some small
    | .r => some buf
  fromSlot
    | .inl .large => some .x
    | .inl .small => some .d
    | .inr .rem => some .r
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) t h <;> cases i <;> cases h <;> rfl

def test : Block Wide := testLink.call Mark.rule (.scan false) .done Mark.stopped

def remainder := remLink.subcall Rem.block
def clearLarge := Block.clear large
def liftSmall := Block.move small large (by decide)
def liftRem := Block.move buf small (by decide)
def clearFlag := Block.clear flag

def round : Block Wide := remainder.seq (clearLarge.seq (liftSmall.seq (liftRem.seq (clearFlag.seq test))))

def roundPrice (w : ℕ) : ℕ := Rem.price w w+11*w+26

theorem test_exec {a w : ℕ} (fit : a<2^w) (b r : List Cell) :
    test.Exec (store (num w a) b r []) (store (num w a) b r (Mark.flag a)) (Mark.price w) := by
  apply testLink.invoke Mark.stopped (Mark.runs_num fit)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem round_exec {a b w : ℕ} (pos : 0<a) (ha : a<2^w) (hb : b<2^w) :
    round.Exec (store (num w a) (num w b) [] [.mark])
      (store (num w (b%a)) (num w a) [] (Mark.flag (b%a))) (roundPrice w) := by
  let x := num w a
  let y := num w b
  let z := num w (b%a)
  have div : remainder.Exec (store x y [] [.mark]) (store x y z [.mark]) (Rem.price w w) := by
    apply remLink.subrun (Rem.exec_nat pos ha hb)
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|i) h <;> cases i <;> first | rfl | cases h
  have clear : clearLarge.Exec (store x y z [.mark]) (store x [] z [.mark]) (y.length+2) :=
    Block.clear_exec large rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have lift : liftSmall.Exec (store x [] z [.mark]) (store [] x z [.mark]) (4*x.length+7) :=
    Block.move_exec small large (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h g <;> cases i <;> first | rfl | exact (h rfl).elim | exact (g rfl).elim)
  have swap : liftRem.Exec (store [] x z [.mark]) (store z x [] [.mark]) (4*z.length+7) :=
    Block.move_exec buf small (by decide) rfl rfl rfl rfl
      (by rintro (i|i) h g <;> cases i <;> first | rfl | exact (h rfl).elim | exact (g rfl).elim)
  have clearM : clearFlag.Exec (store z x [] [.mark]) (store z x [] []) (1+2) :=
    Block.clear_exec (a:=[.mark]) flag rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have next := test_exec ((Nat.mod_lt b pos).trans ha) x []
  refine (div.seq (clear.seq (lift.seq (swap.seq (clearM.seq next))))).mono ?_
  simp only [roundPrice,x,y,z,Update.num_length,Mark.price]
  omega

end BitTape.Gcd
