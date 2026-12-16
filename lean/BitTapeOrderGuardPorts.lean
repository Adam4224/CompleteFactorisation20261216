module

public import BitTapeOrderGuardClassify
public import BitTapeOrderNormalize
public import BitTapePrePad
public import BitTapeModInv

@[expose] public section

/-! Static tape wiring for fixed-width gcd, the Euclidean inverse,
and unsigned canonicalization at the signed coefficient interface. -/
namespace BitTape.Order.Guard
open BitTape.Order.Add (Port bank term ofMag)
open BitTape.Pick.Scalar (num)
open BitTape.Mod

inductive Work where
  | a | n | g | v | sign | unit | proper
  deriving DecidableEq

instance : Fintype Work where
  elems := {.a,.n,.g,.v,.sign,.unit,.proper}
  complete i := by cases i <;> simp

abbrev Wide := Port ⊕ Work

abbrev aa : Wide := .inr .a
abbrev nn : Wide := .inr .n
abbrev gg : Wide := .inr .g
abbrev vv : Wide := .inr .v
abbrev sign : Wide := .inr .sign
abbrev unitFlag : Wide := .inr .unit
abbrev properFlag : Wide := .inr .proper
abbrev out : Wide := .inl .out

structure Data where
  x : List Cell := []
  y : List Cell := []
  out : List Cell := []
  a : List Cell := []
  n : List Cell := []
  g : List Cell := []
  v : List Cell := []
  s : List Cell := []
  u : List Cell := []
  p : List Cell := []

def store (m : Data) : Store Wide Cell
  | .inl i => bank m.x m.y m.out i
  | .inr .a => m.a
  | .inr .n => m.n
  | .inr .g => m.g
  | .inr .v => m.v
  | .inr .sign => m.s
  | .inr .unit => m.u
  | .inr .proper => m.p

theorem fill (x y z : List Cell) : store {x:=x,y:=y,out:=z} = Block.fill Work (bank x y z) := by
  funext i
  rcases i with i|i
  · rfl
  · cases i <;> rfl

def padLink : Link Bool Wide where
  toSlot b := if b then some aa else some gg
  fromSlot
    | .inr .a => some true
    | .inr .g => some false
    | _ => none
  forward := by rintro (_|_) i e <;> cases e <;> rfl
  backward := by rintro (i|i) b e <;> cases i <;> cases e <;> rfl

def pad := padLink.subcall PrePad.block

theorem pad_exec {a N : Nat} (ha : a<N) (m : Data) (hm : m.a=Compact.bin a) (hn : m.g=Compact.bin N) :
    pad.Exec (store m) (store {m with a:=num N.size a,g:=[]}) (5*N.size+10) := by
  have h := PrePad.exec ha
  simp only [num,Update.low_eq]
  apply padLink.subrun h
  · rintro (_|_) <;> simp [Link.get,padLink,PrePad.bank,store,hm,hn]
  · rintro (_|_) <;> rfl
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

def gcdLink : Link Gcd.Port Wide where
  toSlot
    | .small => some vv
    | .large => some gg
  fromSlot
    | .inr .v => some .small
    | .inr .g => some .large
    | _ => none
  forward := by intro i j e; cases i <;> cases e <;> rfl
  backward := by rintro (i|i) j e <;> cases i <;> cases e <;> rfl

def gcd := gcdLink.subcall Gcd.block

theorem gcd_exec {a N w : Nat} (ha : a<2^w) (hN : N<2^w) (m : Data) (hv : m.v=num w a) (hg : m.g=num w N) :
    gcd.Exec (store m) (store {m with v:=[],g:=num w (a.gcd N)}) (Gcd.price w a N) := by
  apply gcdLink.subrun (Gcd.exec ha hN)
  · intro i; cases i <;> simp [Link.get,gcdLink,Gcd.setup,store,hv,hg]
  · intro i; cases i <;> rfl
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

def classLink : Link Classify.Stack Wide where
  toSlot
    | .g => some gg
    | .n => some nn
    | .unit => some unitFlag
    | .proper => some properFlag
    | _ => none
  fromSlot
    | .inr .g => some .g
    | .inr .n => some .n
    | .inr .unit => some .unit
    | .inr .proper => some .proper
    | _ => none
  forward := by intro i j e; cases i <;> cases e <;> rfl
  backward := by rintro (i|i) j e <;> cases i <;> cases e <;> rfl

def classify := classLink.call Classify.rule (.scan true true true) .done Classify.stopped

theorem class_exec {g N w : Nat} (hg : g<2^w) (hN : N<2^w) (one : 1<2^w) (m : Data)
    (a : m.g=num w g) (b : m.n=num w N) (u : m.u=[]) (p : m.p=[]) :
    classify.Exec (store m) (store {m with u:=[.bit (decide (g=1))],p:=[.bit (decide (g≠1 ∧ g≠N))]}) (Classify.price w) := by
  apply classLink.invoke Classify.stopped (Classify.runs hg hN one)
  · intro i; cases i <;> simp [Link.get,classLink,Classify.store,store,a,b,u,p]
  · intro i; cases i <;> simp [Link.get,classLink,Classify.store,store,a,b]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

def invLink : Link BitTape.Mod.Inv.Port Wide where
  toSlot
    | .x => some aa
    | .modulus => some nn
    | .out => some vv
  fromSlot
    | .inr .a => some .x
    | .inr .n => some .modulus
    | .inr .v => some .out
    | _ => none
  forward := by intro i j e; cases i <;> cases e <;> rfl
  backward := by rintro (i|i) j e <;> cases i <;> cases e <;> rfl

def invert := invLink.subcall BitTape.Mod.Inv.block

theorem inv_exec {a N : Nat} (big : 1<N) (ha : a<N) (hu : a.gcd N=1) (m : Data)
    (aa : m.a=num N.size a) (nn : m.n=num N.size N) (v : m.v=[]) :
    invert.Exec (store m) (store {m with v:=num N.size ((a:ZMod N)⁻¹).val}) (BitTape.Mod.Inv.price N.size) := by
  apply invLink.subrun (BitTape.Mod.Inv.exec big ha hu)
  · intro i; cases i <;> simp [Link.get,invLink,BitTape.Mod.Inv.setup,store,aa,nn,v]
  · intro i; cases i <;> simp [Link.get,invLink,BitTape.Mod.Inv.setup,store,aa,nn]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

def normLink (inv : Bool) : Link Port Wide where
  toSlot
    | .x => if inv then some vv else some gg
    | .y => some sign
    | .out => some out
  fromSlot
    | .inr .v => if inv then some .x else none
    | .inr .g => if inv then none else some .x
    | .inr .sign => some .y
    | .inl .out => some .out
    | _ => none
  forward := by intro i j e; cases i <;> cases inv <;> cases e <;> rfl
  backward := by rintro (i|i) j e <;> cases i <;> cases inv <;> cases e <;> rfl

def norm (inv : Bool) := (normLink inv).subcall Normalize.block

theorem norm_inv {w a : Nat} (ha : a<2^w) (m : Data) (v : m.v=num w a) (s : m.s=[.bit false]) (p : m.out=[]) :
    (norm true).Exec (store m) (store {m with v:=[],out:=term (a:ℤ)}) (Normalize.price w) := by
  apply (normLink true).subrun (Normalize.exec_nat ha false)
  · intro i; cases i <;> simp [Link.get,normLink,bank,store,v,s,p,num,Update.low_eq]
  · intro i; cases i <;> simp [Link.get,normLink,bank,store,ofMag,s]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

theorem norm_gcd {w a : Nat} (ha : a<2^w) (m : Data) (g : m.g=num w a) (s : m.s=[.bit false]) (p : m.out=[]) :
    (norm false).Exec (store m) (store {m with g:=[],out:=term (a:ℤ)}) (Normalize.price w) := by
  apply (normLink false).subrun (Normalize.exec_nat ha false)
  · intro i; cases i <;> simp [Link.get,normLink,bank,store,g,s,p,num,Update.low_eq]
  · intro i; cases i <;> simp [Link.get,normLink,bank,store,ofMag,s]
  · rintro (i|i) e <;> cases i <;> first | rfl | cases e

end BitTape.Order.Guard
