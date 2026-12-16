module

public import BitTapeRationalWalk

@[expose] public section

namespace BitTape.Rational.Build
open BitTape.Reduce (L)
open BitXHeap (encode value value_encode)
open Pick.Scalar (num)
open BitTape.Mod.Update (low_eq num_length)
open LiteralPublicRational (Entry code)
open FifthSignedSourceWord (RationalKey)
open NativeMixedLedger (FieldSlot slotID Family Archive)
open Pick.Content (Code item together seq many nat coords factors atoms line bundle summary coordinates)
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 14000
variable {N w k B j m p : ℕ}

def primeLink : Link Parse.I Port where
  toSlot
    | .src => some .src
    | .width => some .width
    | .out => some .prime
    | _ => none
  fromSlot
    | .src => some .src
    | .width => some .width
    | .prime => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def orderLink : Link Parse.I Port where
  toSlot
    | .src => some .src
    | .width => some .width
    | .out => some .order
    | _ => none
  fromSlot
    | .src => some .src
    | .width => some .width
    | .order => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def multLink : Link Parse.I Port where
  toSlot
    | .src => some .src
    | .width => some .width
    | .out => some .mult
    | _ => none
  fromSlot
    | .src => some .src
    | .width => some .width
    | .mult => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def slotLink : Link Slot.I Port where
  toSlot
    | .query => some .prime
    | .table => some .table
    | .out => some .denom
    | _ => none
  fromSlot
    | .prime => some .query
    | .table => some .table
    | .denom => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def signLink : Link Labels.I Port where
  toSlot
    | .head => some .sign
    | .mult => some .mult
    | .dst => some .dst
    | _ => none
  fromSlot
    | .sign => some .head
    | .mult => some .mult
    | .dst => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def denomLink : Link Labels.I Port where
  toSlot
    | .head => some .denom
    | .mult => some .mult
    | .dst => some .dst
    | _ => none
  fromSlot
    | .denom => some .head
    | .mult => some .mult
    | .dst => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def computeLink : Link Prime.Port Port where
  toSlot
    | .mult => some .mult
    | .prime => some .prime
    | .order => some .order
    | .modulus => some .modulus
    | .key => some .key
    | .residue => some .residue
    | .product => some .exp
    | _ => none
  fromSlot
    | .mult => some .mult
    | .prime => some .prime
    | .order => some .order
    | .modulus => some .modulus
    | .key => some .key
    | .residue => some .residue
    | .exp => some .product
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def emitLink : Link Emit.I Port where
  toSlot
    | .key => some .key
    | .residue => some .residue
    | .exp => some .exp
    | .dst => some .dst
    | _ => none
  fromSlot
    | .key => some .key
    | .residue => some .residue
    | .exp => some .exp
    | .dst => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def getPrime := primeLink.call Parse.rule .read .done Parse.stopped
def getOrder := orderLink.call Parse.rule .read .done Parse.stopped
def getMult := multLink.call Parse.rule .read .done Parse.stopped
def getSlot := slotLink.call Slot.rule (.scan true) .done Slot.stopped
def putSign := signLink.call Labels.rule .header .done Labels.stopped
def putDen := denomLink.call Labels.rule .header .done Labels.stopped
def compute := computeLink.subcall Prime.program
def putPrime := emitLink.call Emit.rule .rotate .done Emit.stopped
def factor := ((getPrime.seq getOrder).seq compute).seq putPrime
def factorPrice (B n : ℕ) := 6*B+9+Prime.price B n+Emit.price B n
def marks := putSign.seq putDen
def markPrice (B n : ℕ) := Labels.price B n+1+Labels.price B n

variable {F : Family N k} {D : L}

theorem getPrime_exec (F : Family N k) (D M s o : L) (fit : p.size≤B) :
    getPrime.Exec (mem F B D M (stream nat p++s) o)
      (bank F B D M s o (num B p) [] [] [] []) (3*B+3) :=
  primeLink.invoke Parse.stopped (Parse.run s fit) (by intro i;cases i <;> rfl)
    (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)

theorem factor_exec {e : ℕ} (pos : 0<N) (width : 0<B) (hm : m<2^B) (hp : p.size≤B) (he : e.size≤B) :
    stage F B D (times B m) factor (stream coords (p,e))
      (packet F.keyResidue B (Emit.term m p e)) (factorPrice B N.size) := by
  intro s o
  let M := times B m
  let x := num B p
  let y := num B e
  let i := num (B+B) (code (.prime p))
  let r := num N.size (p%N)
  let a := num (B+B) (m*e)
  have q := getPrime_exec F D M (stream nat e++s) o hp
  have z : getOrder.Exec (bank F B D M (stream nat e++s) o x [] [] [] [])
      (bank F B D M s o x y [] [] []) (3*B+3) :=
    orderLink.invoke Parse.stopped (Parse.run s he) (by intro i;cases i <;> rfl)
      (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)
  have c : compute.Exec (bank F B D M s o x y [] [] [])
      (bank F B D M s o [] [] i r a) (Prime.price B N.size) :=
    computeLink.subrun (Prime.exec pos width hm (Nat.size_le.mp hp) (Nat.size_le.mp he))
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  have t : putPrime.Exec (bank F B D M s o [] [] i r a)
      (mem F B D M s (push (packet F.keyResidue B (Emit.term m p e)) o)) (Emit.price B N.size) :=
    emitLink.invoke Emit.stopped (Emit.run F B m p e o) (by intro i;cases i <;> rfl)
      (by intro i;cases i <;> rfl) (by intro i h;cases i <;> first | rfl | cases h)
  rw [coords,pair_eq,List.append_assoc]
  exact (((q.seq z).seq c).seq t).mono (by unfold factorPrice;omega)

def pairPackets (F : Family N k) (B j m : ℕ) :=
  packet F.keyResidue B (.sign,(m:ℤ)) ++ packet F.keyResidue B (.denominator j,(m:ℤ))

theorem marks_exec (F : Family N k) (j : ℕ) (s o : L) (fit : m<2^B) :
    marks.Exec (mem F B (den F B j) (times B m) s o)
      (mem F B (den F B j) (times B m) s (push (pairPackets F B j m) o)) (markPrice B N.size) := by
  let D := den F B j
  let M := times B m
  let p := push (packet F.keyResidue B (.sign,(m:ℤ))) o
  have x : putSign.Exec (mem F B D M s o) (mem F B D M s p) (Labels.price B N.size) :=
    signLink.invoke Labels.stopped (Labels.run F.keyResidue .sign fit o)
      (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
      (by intro i h;cases i <;> first | rfl | cases h)
  rw [pairPackets,push_append]
  exact x.seq (denomLink.invoke Labels.stopped (Labels.run F.keyResidue (.denominator j) fit p)
    (by intro i;cases i <;> rfl) (by intro i;cases i <;> rfl)
    (by intro i h;cases i <;> first | rfl | cases h))

end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.factor_exec
#print axioms BitTape.Rational.Build.marks_exec
