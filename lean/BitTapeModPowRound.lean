module

public import BitTapeModBranch

@[expose] public section

/-! One low-first exponent round. The current base is copied into the
multiplier port before either an accumulator update or a squaring. -/
namespace BitTape.Mod.Pow
open BitTape.Pick.Scalar (num)

inductive Port where
  | acc
  | base
  | modulus
  | exponent
  deriving DecidableEq

instance : Fintype Port where
  elems := {.acc,.base,.modulus,.exponent}
  complete i := by cases i <;> simp

def setup (a b n e : List Cell) : Store Port Cell
  | .acc => a
  | .base => b
  | .modulus => n
  | .exponent => e

abbrev Wide := Port ⊕ Unit

def store (a b n e t : List Cell) : Store Wide Cell
  | .inl i => setup a b n e i
  | .inr _ => t

theorem fill (a b n e : List Cell) : store a b n e [] = Block.fill Unit (setup a b n e) := by
  funext i
  cases i <;> rfl

def frame (a b n e : List Cell) : Store Wide Cell := store a b n e []

def receive (square : Bool) : Port := if square then .base else .acc

def slots (square : Bool) : Ports Pick.Scalar.Port Wide where
  slot
    | .acc => .inl (receive square)
    | .mult => .inr ()
    | .modulus => .inl .modulus
  owner
    | .inr _ => some .mult
    | .inl .modulus => some .modulus
    | .inl i => if i=receive square then some .acc else none
  own := by intro i; cases i <;> cases square <;> rfl
  unique := by
    rintro (i|i) t h
    · cases i <;> cases square <;> cases h <;> rfl
    · cases i; cases h; rfl

def copyBase := Block.copy (Sum.inl (β:=Unit) Port.base) (.inr ()) (by decide)
def mounted (square : Bool) := Mount.block (slots square) Update.block

def timesBase (square : Bool) : Block Wide := copyBase.seq (mounted square)

def timesPrice (w : ℕ) : ℕ := Update.price w+3*w+5

private theorem copy_exec (a b n e : List Cell) :
    copyBase.Exec (frame a b n e) (store a b n e b) (3*b.length+4) :=
  Block.copy_exec _ _ (by decide) rfl rfl rfl (by
    rintro (i|i) h
    · rfl
    · cases i; exact (h rfl).elim)

private theorem placeAcc (a b n e u : List Cell) :
    (slots false).put (frame [] b [] e) (Pick.Scalar.setup a u n) = store a b n e u := by
  funext i
  rcases i with i|i
  · cases i <;> rfl
  · rfl

private theorem placeSquare (a b n e u : List Cell) :
    (slots true).put (frame a [] [] e) (Pick.Scalar.setup b u n) = store a b n e u := by
  funext i
  rcases i with i|i
  · cases i <;> rfl
  · rfl

theorem times_exec {N w a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<N) (hb : b<N)
    (e : List Cell) :
    (timesBase false).Exec (frame (num w a) (num w b) (num w N) e)
      (frame (num w (a*b%N)) (num w b) (num w N) e) (timesPrice w) := by
  have h := Mount.exec (slots false) (Update.exec pos fit ha hb) (frame [] (num w b) [] e)
  rw [placeAcc,placeAcc] at h
  have copy := copy_exec (num w a) (num w b) (num w N) e
  simp only [Update.num_length] at copy
  exact (copy.seq h).mono (by unfold timesPrice; omega)

theorem square_exec {N w a b : ℕ} (pos : 0<N) (fit : N<2^w) (hb : b<N) (e : List Cell) :
    (timesBase true).Exec (frame (num w a) (num w b) (num w N) e)
      (frame (num w a) (num w (b*b%N)) (num w N) e) (timesPrice w) := by
  have h := Mount.exec (slots true) (Update.exec pos fit hb hb) (frame (num w a) [] [] e)
  rw [placeSquare,placeSquare] at h
  have copy := copy_exec (num w a) (num w b) (num w N) e
  simp only [Update.num_length] at copy
  exact (copy.seq h).mono (by unfold timesPrice; omega)

def expPort : Wide := .inl .exponent
def basePort : Wide := .inl .base

def testBit := Branch.block (timesBase false) expPort

def round : Block Wide := testBit.seq (timesBase true)

def roundPrice (w : ℕ) : ℕ := 2*timesPrice w+3

def choose (N a b : ℕ) (c : Bool) : ℕ := if c then a*b%N else a

theorem round_exec {N w a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<N) (hb : b<N)
    (c : Bool) (e : List Cell) :
    round.Exec (frame (num w a) (num w b) (num w N) (.bit c :: e))
      (frame (num w (choose N a b c)) (num w (b*b%N)) (num w N) e) (roundPrice w) := by
  have onlyExp (i : Wide) (h : i ≠ expPort) :
      frame (num w a) (num w b) (num w N) (.bit c :: e) i =
        frame (num w a) (num w b) (num w N) e i := by
    rcases i with i|i
    · cases i <;> first | rfl | exact (h rfl).elim
    · rfl
  cases c with
  | false =>
    have skip := Branch.skip (timesBase false) expPort
      (m:=frame (num w a) (num w b) (num w N) (.bit false :: e))
      (s:=frame (num w a) (num w b) (num w N) e) rfl onlyExp
    exact (skip.seq (square_exec pos fit hb e)).mono (by unfold roundPrice; omega)
  | true =>
    have one := Branch.run (timesBase false) expPort
      (m:=frame (num w a) (num w b) (num w N) (.bit true :: e))
      rfl onlyExp (times_exec pos fit ha hb e)
    have h := one.seq (square_exec pos fit (a:=a*b%N) hb e)
    exact h.mono (by unfold roundPrice; omega)

end BitTape.Mod.Pow
