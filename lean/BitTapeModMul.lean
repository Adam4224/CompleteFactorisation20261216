module

public import BitTapeModRemainder
public import BitTapeModMount
public import BitTapeRect
public import BitTapeMove

@[expose] public section

/-! Multiply two low-first operands and reduce the product using a
caller-supplied modulus word. All three inputs are retained. -/
namespace BitTape.Mod.Mul
open BitXHeap (encode value rem)

inductive Port where
  | x
  | y
  | modulus
  | r
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.y,.modulus,.r}
  complete i := by cases i <;> simp

def setup (x y n r : List Cell) : Store Port Cell
  | .x => x
  | .y => y
  | .modulus => n
  | .r => r

abbrev Wide := Port ⊕ Unit

private def wideStore (x y n r z : List Cell) : Store Wide Cell
  | .inl i => setup x y n r i
  | .inr _ => z

private theorem wideFill (x y n r : List Cell) :
    wideStore x y n r [] = Block.fill Unit (setup x y n r) := by
  funext i
  cases i <;> rfl

def rectLink : Link Rect.Stack Wide where
  toSlot
    | .left => some (.inl .x)
    | .right => some (.inl .y)
    | .acc => some (.inr ())
    | _ => none
  fromSlot
    | .inl .x => some .left
    | .inl .y => some .right
    | .inr _ => some .acc
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) t h
    · cases i <;> cases h <;> rfl
    · cases i; cases h; rfl

def remLink : Link Verify.Stack Wide where
  toSlot
    | .x => some (.inr ())
    | .d => some (.inl .modulus)
    | .rem => some (.inl .r)
    | _ => none
  fromSlot
    | .inr _ => some .x
    | .inl .modulus => some .d
    | .inl .r => some .rem
    | _ => none
  forward := by intro i t h; cases i <;> cases h <;> rfl
  backward := by
    rintro (i|i) t h
    · cases i <;> cases h <;> rfl
    · cases i; cases h; rfl

def mulWide := rectLink.call (Rect.rule false) .seed .done (Rect.stopped false)
def remWide := remLink.call Rem.rule .numerator Rem.done Rem.stopped

private theorem mulWide_exec (x y : List Bool) (n r : List Cell) :
    mulWide.Exec (wideStore (bits x) (bits y) n r [])
      (wideStore (bits x) (bits y) n r (bits (Rect.mulBits x y))) (Rect.price x.length y.length) := by
  apply rectLink.invoke (Rect.stopped false) (Rect.runs_exact false x y)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h
    · cases i <;> rfl
    · cases h

private theorem remWide_exec (x y : List Cell) (z n : List Bool) :
    remWide.Exec (wideStore x y (bits n) [] (bits z))
      (wideStore x y (bits n) (bits (rem n z)) (bits z)) (Rem.price z.length n.length) := by
  apply remLink.invoke Rem.stopped (Rem.runs z n)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h
    · cases i <;> first | rfl | cases h
    · cases h

def block : Block Port := Mount.hide (mulWide.seq (remWide.seq (Block.clear (.inr ()))))

def price (a b n : ℕ) : ℕ := Rect.price a b+Rem.price (a+b) n+a+b+4

theorem exec (x y n : List Bool) :
    block.Exec (setup (bits x) (bits y) (bits n) [])
      (setup (bits x) (bits y) (bits n) (bits (rem n (Rect.mulBits x y)))) (price x.length y.length n.length) := by
  let z := Rect.mulBits x y
  have make := mulWide_exec x y (bits n) []
  have reduce := remWide_exec (bits x) (bits y) z n
  have erase := Block.clear_exec (I:=Wide) (Sum.inr ())
    (m:=wideStore (bits x) (bits y) (bits n) (bits (rem n z)) (bits z))
    (s:=wideStore (bits x) (bits y) (bits n) (bits (rem n z)) []) rfl rfl
    (by
      rintro (i|i) h
      · rfl
      · cases i; exact (h rfl).elim)
  simp only [show z.length=x.length+y.length from Rect.mulBits_length x y] at reduce
  change (Block.clear (I:=Wide) (.inr ())).Exec _ _ ((bits z).length+2) at erase
  simp only [Verify.bits_length,show z.length=x.length+y.length from Rect.mulBits_length x y] at erase
  apply Mount.hide_exec (P:=mulWide.seq (remWide.seq (Block.clear (.inr ()))))
  rw [←wideFill,←wideFill]
  refine (make.seq (reduce.seq erase)).mono ?_
  unfold price
  omega

theorem exec_nat {w N a b : ℕ} (pos : 0<N) (fit : N<2^w) (ha : a<N) (hb : b<N) :
    block.Exec (setup (bits (encode w a)) (bits (encode w b)) (bits (encode w N)) [])
      (setup (bits (encode w a)) (bits (encode w b)) (bits (encode w N)) (bits (encode w (a*b%N)))) (price w w w) := by
  let d := encode w N
  let z := Rect.mulBits (encode w a) (encode w b)
  have value_d : value d = N := BitXHeap.value_encode fit
  have value_z : value z = a*b := by
    rw [show z = Rect.mulBits (encode w a) (encode w b) from rfl,Rect.mulBits_value,
      BitXHeap.value_encode (ha.trans fit),BitXHeap.value_encode (hb.trans fit)]
  have eq := BitXHeap.rem_eq d z (by rw [value_d]; exact pos)
  have shape : rem d z = encode w (a*b%N) := by
    have h := BitXHeap.encode_value (rem d z)
    rw [eq.1,eq.2,value_d,value_z,show d.length=w from BitXHeap.encode_length _ _] at h
    exact h.symm
  have h := exec (encode w a) (encode w b) d
  change block.Exec _ (setup _ _ _ (bits (rem d z))) _ at h
  rw [shape] at h
  simpa only [d,BitXHeap.encode_length] using h

theorem price_eq (w : ℕ) : price w w w = 6*w^2+21*w+14 := by
  unfold price Rect.price Rem.price
  ring

end BitTape.Mod.Mul
#print axioms BitTape.Mod.Mul.exec_nat
