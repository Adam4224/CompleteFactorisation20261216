module

public import BitTapeModMul
public import BitTapePickScalarCore

@[expose] public section

/-! An in-place modular multiplier for the chronological scalar consumer. -/
namespace BitTape.Mod.Update
open BitXHeap (encode)
open BitTape.Pick.Scalar (Port setup num Spec)

private theorem half (n i w : ℕ) : digits n (i+1) w = digits (n/2) i w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih => simp only [digits,Nat.testBit_add_one,ih (i+1)]

theorem low_eq (n w : ℕ) : low n w = encode w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    simp only [low,digits,half,encode,Nat.testBit_zero]
    exact congrArg (List.cons (decide (n % 2 = 1))) (ih (n/2))

@[simp] theorem num_length (w n : ℕ) : (num w n).length = w := by
  simp [num,low]

abbrev Wide := Port ⊕ Unit
def result : Wide := .inr ()
def acc : Wide := .inl .acc
def mult : Wide := .inl .mult
def modulus : Wide := .inl .modulus

private def wideStore (a b m r : List Cell) : Store Wide Cell
  | .inl i => setup a b m i
  | .inr _ => r

private theorem wideFill (a b m : List Cell) : wideStore a b m [] = Block.fill Unit (setup a b m) := by
  funext i
  cases i <;> rfl

def ports : Ports Mul.Port Wide where
  slot
    | .x => acc
    | .y => mult
    | .modulus => modulus
    | .r => result
  owner
    | .inl .acc => some .x
    | .inl .mult => some .y
    | .inl .modulus => some .modulus
    | .inr _ => some .r
  own := by intro i; cases i <;> rfl
  unique := by
    rintro (i|i) t h
    · cases i <;> cases h <;> rfl
    · cases i; cases h; rfl

private theorem place (a b m r : List Cell) :
    ports.put (fun _ => []) (Mul.setup a b m r) = wideStore a b m r := by
  funext i
  rcases i with i|i
  · cases i <;> rfl
  · rfl

def multiply := Mount.block ports Mul.block
def erased := (Block.clear acc).seq (Block.clear mult)
def moveBack := Block.move result acc (by decide)
def wide := multiply.seq (erased.seq moveBack)

def block : Block Port := Mount.hide wide

def price (w : ℕ) : ℕ := Mul.price w w w+6*w+14

theorem exec {w N a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<N) (hb : b<N) :
    block.Exec (setup (num w a) (num w b) (num w N)) (setup (num w (a*b%N)) [] (num w N)) (price w) := by
  let x := num w a
  let y := num w b
  let n := num w N
  let r := num w (a*b%N)
  have mul := Mount.exec ports (Mul.exec_nat pos fit ha hb) (fun _ => [])
  rw [place,place] at mul
  simp only [←low_eq,←show x=bits (low a w) from rfl,←show y=bits (low b w) from rfl,
    ←show n=bits (low N w) from rfl,←show r=bits (low (a*b%N) w) from rfl] at mul
  have clearA : (Block.clear acc).Exec (wideStore x y n r) (wideStore [] y n r) (x.length+2) :=
    Block.clear_exec acc rfl rfl (by
      rintro (i|i) h
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  have clearM : (Block.clear mult).Exec (wideStore [] y n r) (wideStore [] [] n r) (y.length+2) :=
    Block.clear_exec mult rfl rfl (by
      rintro (i|i) h
      · cases i <;> first | rfl | exact (h rfl).elim
      · rfl)
  have move : moveBack.Exec (wideStore [] [] n r) (wideStore r [] n []) (4*r.length+7) :=
    Block.move_exec result acc (by decide) rfl rfl rfl rfl (by
      rintro (i|i) h j
      · cases i <;> first | rfl | exact (j rfl).elim
      · cases i; exact (h rfl).elim)
  apply Mount.hide_exec (P:=wide)
  rw [←wideFill,←wideFill]
  refine (mul.seq ((clearA.seq clearM).seq move)).mono ?_
  simp only [price,x,y,r,num_length]
  omega

theorem spec {N w : ℕ} (pos : 0<N) (fit : N<2^w) : Spec N w (price w) block :=
  fun _ _ ha hb => exec pos fit ha hb

theorem price_eq (w : ℕ) : price w = 6*w^2+27*w+28 := by rw [price,Mul.price_eq]; omega

theorem paid_le (w : ℕ) : 2*price w ≤ 56*(w+1)^2 := by
  rw [price_eq]
  ring_nf
  omega

end BitTape.Mod.Update
#print axioms BitTape.Mod.Update.spec
