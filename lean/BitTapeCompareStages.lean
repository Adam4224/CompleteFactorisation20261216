module

public import BitTapeCompareMin
public import BitTapeModSub
public import BitTapeVerify

@[expose] public section

/-! Fixed named tapes for the post-reconstruction comparison. -/
namespace BitTape.Compare
open BitTape.Mod

inductive Port where
  | left | right | modulus | factor | status
  deriving DecidableEq

instance : Fintype Port where
  elems := {.left,.right,.modulus,.factor,.status}
  complete i := by cases i <;> simp

inductive Work where
  | small | gcd | remainder | quotient
  deriving DecidableEq

instance : Fintype Work where
  elems := {.small,.gcd,.remainder,.quotient}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

def left : Wide := .inl .left
def right : Wide := .inl .right
def modulus : Wide := .inl .modulus
def factor : Wide := .inl .factor
def status : Wide := .inl .status
def small : Wide := .inr .small
def gcd : Wide := .inr .gcd
def residual : Wide := .inr .remainder
def quotient : Wide := .inr .quotient

def bank (r z n f s : List Cell) : Store Port Cell
  | .left => r
  | .right => z
  | .modulus => n
  | .factor => f
  | .status => s

def store (r z n f s x g d q : List Cell) : Store Wide Cell
  | .inl i => bank r z n f s i
  | .inr .small => x
  | .inr .gcd => g
  | .inr .remainder => d
  | .inr .quotient => q

theorem fill (r z n f s : List Cell) :
    store r z n f s [] [] [] [] = Block.fill Work (bank r z n f s) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def diffLink : Link Sub.Port Wide where
  toSlot
    | .x => some left
    | .y => some right
    | .n => some modulus
    | .r => some small
  fromSlot
    | .inl .left => some .x
    | .inl .right => some .y
    | .inl .modulus => some .n
    | .inr .small => some .r
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def gcdLink : Link Gcd.Port Wide where
  toSlot
    | .small => some small
    | .large => some gcd
  fromSlot
    | .inr .small => some .small
    | .inr .gcd => some .large
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def verifyLink : Link Verify.Port Wide where
  toSlot
    | .x => some modulus
    | .d => some gcd
    | .status => some status
  fromSlot
    | .inl .modulus => some .x
    | .inl .status => some .status
    | .inr .gcd => some .d
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def divideLink : Link Div.Port Wide where
  toSlot
    | .x => some modulus
    | .d => some gcd
    | .r => some residual
    | .q => some quotient
  fromSlot
    | .inl .modulus => some .x
    | .inr .gcd => some .d
    | .inr .remainder => some .r
    | .inr .quotient => some .q
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def minLink : Link Min.Stack Wide where
  toSlot
    | .x => some gcd
    | .y => some quotient
    | .out => some factor
    | _ => none
  fromSlot
    | .inl .factor => some .out
    | .inr .gcd => some .x
    | .inr .quotient => some .y
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def differ := diffLink.subcall Sub.block
def copyN := Block.copy modulus gcd (by decide)
def euclid := gcdLink.subcall Gcd.block
def verify := verifyLink.subcall Verify.block
def divide := divideLink.subcall Div.block
def selectMin := minLink.call Min.rule (.scan false) .done Min.stopped
def clear := (Block.clear gcd).seq ((Block.clear residual).seq (Block.clear quotient))

open BitTape.Pick.Scalar (num)

theorem diff_exec {N w : ℕ} [NeZero N] (fit : N<2^w) (a b : ZMod N) :
    differ.Exec (store (num w a.val) (num w b.val) (num w N) [] [] [] [] [] [])
      (store (num w a.val) (num w b.val) (num w N) [] [] (num w (a-b).val) [] [] []) (Sub.price w) := by
  apply diffLink.subrun (Sub.exec_residue fit a b)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem copy_exec (r z s n : List Cell) :
    copyN.Exec (store r z n [] [] s [] [] []) (store r z n [] [] s n [] []) (3*n.length+4) :=
  Block.copy_exec modulus gcd (by decide) rfl rfl rfl
    (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)

theorem gcd_exec {a n w : ℕ} (ha : a<2^w) (hn : n<2^w) (r z : List Cell) :
    euclid.Exec (store r z (num w n) [] [] (num w a) (num w n) [] [])
      (store r z (num w n) [] [] [] (num w (a.gcd n)) [] []) (Gcd.price w a n) := by
  apply gcdLink.subrun (Gcd.exec ha hn)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

def validBits (w n a : ℕ) := BitXHeap.verify (low n w) (low a w)

theorem verify_exec (w N d : ℕ) (x y : List Cell) :
    verify.Exec (store x y (num w N) [] [] [] (num w d) [] [])
      (store x y (num w N) [] [.bit (validBits w N d)] [] (num w d) [] []) (Verify.price w) := by
  have h := Verify.exec (low N w) (low d w) (by simp [low])
  simp only [low,digits_length] at h
  apply verifyLink.subrun h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem divide_exec {w n d : ℕ} (pos : 0<d) (hn : n<2^w) (hd : d<2^w) (x y status : List Cell) :
    divide.Exec (store x y (num w n) [] status [] (num w d) [] [])
      (store x y (num w n) [] status [] (num w d) (num w (n%d)) (num w (n/d))) (Rem.price w w) := by
  apply divideLink.subrun (Div.exec_nat pos hd hn)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem min_exec {w d q : ℕ} (hd : d<2^w) (hq : q<2^w) (x y n status rem : List Cell) :
    selectMin.Exec (store x y n [] status [] (num w d) rem (num w q))
      (store x y n (num w (min d q)) status [] (num w d) rem (num w q)) (Min.price w) := by
  apply minLink.invoke Min.stopped (Min.runs hd hq)
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem clear_exec (x y n f status g d q : List Cell) :
    clear.Exec (store x y n f status [] g d q) (store x y n f status [] [] [] [])
      (g.length+d.length+q.length+8) := by
  have a : (Block.clear gcd).Exec (store x y n f status [] g d q)
      (store x y n f status [] [] d q) (g.length+2) :=
    Block.clear_exec gcd rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have b : (Block.clear residual).Exec (store x y n f status [] [] d q)
      (store x y n f status [] [] [] q) (d.length+2) :=
    Block.clear_exec residual rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  have c : (Block.clear quotient).Exec (store x y n f status [] [] [] q)
      (store x y n f status [] [] [] []) (q.length+2) :=
    Block.clear_exec quotient rfl rfl
      (by rintro (i|i) h <;> cases i <;> first | rfl | exact (h rfl).elim)
  exact (a.seq (b.seq c)).mono (by omega)

end BitTape.Compare
