module

public import BitTapeModInvSeed
public import BitTapeModDivision
public import BitTapeModMulFitting
public import BitTapeGcd

@[expose] public section

/-! A fixed register bank for an extended Euclidean round. The two
coefficient words and all quotient products use the original width. -/
namespace BitTape.Mod.Inv
open BitTape.Pick.Scalar (num)

inductive Port where
  | x | modulus | out
  deriving DecidableEq

instance : Fintype Port where
  elems := {.x,.modulus,.out}
  complete i := by cases i <;> simp

inductive Work where
  | small | large | coSmall | coLarge | r | q | product | next | flag
  deriving DecidableEq

instance : Fintype Work where
  elems := {.small,.large,.coSmall,.coLarge,.r,.q,.product,.next,.flag}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

def x : Wide := .inl .x
def n : Wide := .inl .modulus
def out : Wide := .inl .out
def small : Wide := .inr .small
def large : Wide := .inr .large
def coSmall : Wide := .inr .coSmall
def coLarge : Wide := .inr .coLarge
def r : Wide := .inr .r
def q : Wide := .inr .q
def product : Wide := .inr .product
def nextSlot : Wide := .inr .next
def flag : Wide := .inr .flag

structure Data where
  x : List Cell := []
  n : List Cell := []
  out : List Cell := []
  small : List Cell := []
  large : List Cell := []
  coSmall : List Cell := []
  coLarge : List Cell := []
  r : List Cell := []
  q : List Cell := []
  product : List Cell := []
  next : List Cell := []
  flag : List Cell := []

def setup (x n out : List Cell) : Store Port Cell
  | .x => x
  | .modulus => n
  | .out => out

def bank (m : Data) : Store Wide Cell
  | .inl i => setup m.x m.n m.out i
  | .inr .small => m.small
  | .inr .large => m.large
  | .inr .coSmall => m.coSmall
  | .inr .coLarge => m.coLarge
  | .inr .r => m.r
  | .inr .q => m.q
  | .inr .product => m.product
  | .inr .next => m.next
  | .inr .flag => m.flag

theorem fill (x n out : List Cell) :
    bank {x:=x,n:=n,out:=out} = Block.fill Work (setup x n out) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def frame {N : ℕ} (w : ℕ) (x : List Cell) (a b : ℕ) (u v : ZMod N) : Data :=
  {x:=x,n:=num w N,small:=num w a,large:=num w b,coSmall:=num w u.val,coLarge:=num w v.val,flag:=Gcd.Mark.flag a}

def seedLink : Link Seed.Stack Wide where
  toSlot
    | .modulus => some n
    | .one => some coSmall
    | .zero => some coLarge
    | _ => none
  fromSlot
    | .inl .modulus => some .modulus
    | .inr .coSmall => some .one
    | .inr .coLarge => some .zero
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def testLink : Link Gcd.Mark.Stack Wide where
  toSlot
    | .input => some small
    | .flag => some flag
    | _ => none
  fromSlot
    | .inr .small => some .input
    | .inr .flag => some .flag
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def divLink : Link Div.Port Wide where
  toSlot
    | .x => some large
    | .d => some small
    | .r => some r
    | .q => some q
  fromSlot
    | .inr .large => some .x
    | .inr .small => some .d
    | .inr .r => some .r
    | .inr .q => some .q
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def mulLink : Link Mul.Port Wide where
  toSlot
    | .x => some q
    | .y => some coSmall
    | .modulus => some n
    | .r => some product
  fromSlot
    | .inr .q => some .x
    | .inr .coSmall => some .y
    | .inl .modulus => some .modulus
    | .inr .product => some .r
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def subLink : Link Sub.Port Wide where
  toSlot
    | .x => some coLarge
    | .y => some product
    | .n => some n
    | .r => some nextSlot
  fromSlot
    | .inr .coLarge => some .x
    | .inr .product => some .y
    | .inl .modulus => some .n
    | .inr .next => some .r
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by rintro (i|i) j h <;> cases i <;> cases h <;> rfl

def seed := seedLink.call Seed.rule (.scan true) .done Seed.stopped
def test := testLink.call Gcd.Mark.rule (.scan false) .done Gcd.Mark.stopped
def divide := divLink.subcall Div.block
def times := mulLink.subcall Mul.block
def subtract := subLink.subcall Sub.block

theorem seed_exec {N w : ℕ} (pos : 0<w) (m : Data) (width : m.n=num w N)
    (one : m.coSmall=[]) (zero : m.coLarge=[]) :
    seed.Exec (bank m) (bank {m with coSmall:=num w 1,coLarge:=num w 0}) (Seed.price w) := by
  apply seedLink.invoke Seed.stopped (Seed.runs N pos)
  · intro i; cases i <;> simp [Link.get,seedLink,Seed.store,bank,setup,n,coSmall,coLarge,width,one,zero]
  · intro i; cases i <;> simp [Link.get,seedLink,Seed.store,bank,setup,n,coSmall,coLarge,width]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem test_exec {w a : ℕ} (fit : a<2^w) (m : Data) (numSmall : m.small=num w a) (blank : m.flag=[]) :
    test.Exec (bank m) (bank {m with flag:=Gcd.Mark.flag a}) (Gcd.Mark.price w) := by
  apply testLink.invoke Gcd.Mark.stopped (Gcd.Mark.runs_num fit)
  · intro i; cases i <;> simp [Link.get,testLink,Gcd.Mark.store,bank,small,flag,numSmall,blank]
  · intro i; cases i <;> simp [Link.get,testLink,Gcd.Mark.store,bank,small,flag,numSmall]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem divide_exec {w a b : ℕ} (pos : 0<a) (ha : a<2^w) (hb : b<2^w) (m : Data)
    (sm : m.small=num w a) (lg : m.large=num w b) (emptyR : m.r=[]) (emptyQ : m.q=[]) :
    divide.Exec (bank m) (bank {m with r:=num w (b%a),q:=num w (b/a)}) (Rem.price w w) := by
  apply divLink.subrun (Div.exec_nat pos ha hb)
  · intro i; cases i <;> simp [Link.get,divLink,Div.bank,bank,large,small,r,q,sm,lg,emptyR,emptyQ]
  · intro i; cases i <;> simp [Link.get,divLink,Div.bank,bank,large,small,r,q,sm,lg]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem times_exec {N w a b : ℕ} (pos : 0<N) (hn : N<2^w) (ha : a<2^w) (hb : b<2^w) (m : Data)
    (ma : m.q=num w a) (mb : m.coSmall=num w b) (mn : m.n=num w N) (blank : m.product=[]) :
    times.Exec (bank m) (bank {m with product:=num w (a*b%N)}) (Mul.price w w w) := by
  apply mulLink.subrun (Mul.exec_fitting pos hn ha hb)
  · intro i; cases i <;> simp [Link.get,mulLink,Mul.setup,bank,setup,q,coSmall,n,product,ma,mb,mn,blank]
  · intro i; cases i <;> simp [Link.get,mulLink,Mul.setup,bank,setup,q,coSmall,n,product,ma,mb,mn]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

theorem subtract_exec {N w : ℕ} [NeZero N] (fit : N<2^w) (a b : ZMod N) (m : Data)
    (ma : m.coLarge=num w a.val) (mb : m.product=num w b.val) (mn : m.n=num w N) (blank : m.next=[]) :
    subtract.Exec (bank m) (bank {m with next:=num w (a-b).val}) (Sub.price w) := by
  apply subLink.subrun (Sub.exec_residue fit a b)
  · intro i; cases i <;> simp [Link.get,subLink,Sub.bank,bank,setup,coLarge,product,n,nextSlot,ma,mb,mn,blank]
  · intro i; cases i <;> simp [Link.get,subLink,Sub.bank,bank,setup,coLarge,product,n,nextSlot,ma,mb,mn]
  · rintro (i|i) h <;> cases i <;> first | rfl | cases h

end BitTape.Mod.Inv
