module

public import BitTapeRationalHeader
public import BitTapeRationalCounter

@[expose] public section

/-! Layout for building the short resident key table from raw field
denominators. The counter names each entry before it is incremented. -/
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

namespace Prepare

inductive Port where
  | width | modulus | src | table | sign | counter | arg | square | key | res | back | zero | one
  deriving DecidableEq

instance : Fintype Port := ⟨{.width,.modulus,.src,.table,.sign,.counter,.arg,.square,
  .key,.res,.back,.zero,.one},by intro i;cases i <;> simp⟩

def bank (B N : ℕ) (src back count arg sq key res table sign zero one : L) : Store Port Cell
  | .width => zeros B
  | .modulus => num N.size N
  | .src => src
  | .back => back
  | .counter => count
  | .arg => arg
  | .square => sq
  | .key => key
  | .res => res
  | .table => table
  | .sign => sign
  | .zero => zero
  | .one => one

def mem (B N : ℕ) (s t c a q k r : L) := bank B N s t c a q k r [] [] [] []
def frame (B N j : ℕ) (s t : L) := mem B N s t (num B j) [] [] [] []
def finish (B N : ℕ) (a b : L) := bank B N [] [] [] [] [] [] [] a b [] []
def source (F : Family N k) := (List.range (k+1)).flatMap (fun j=>stream nat (F.denominator j))
def initial (F : Family N k) (B : ℕ) := mem B N (source F) [] [] [] [] [] []
def ready (F : Family N k) (B : ℕ) := finish B N (Slot.table F B) (annotation F.keyResidue B .sign)

def parseLink : Link Parse.I Port where
  toSlot
    | .src => some .src
    | .width => some .width
    | .out => some .arg
    | _ => none
  fromSlot
    | .src => some .src
    | .width => some .width
    | .arg => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def remLink : Link Mod.Rem.Port Port where
  toSlot
    | .x => some .arg
    | .d => some .modulus
    | .r => some .res
  fromSlot
    | .arg => some .x
    | .modulus => some .d
    | .res => some .r
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def squareLink : Link Rect.Stack Port where
  toSlot
    | .left => some .counter
    | .right => some .arg
    | .acc => some .square
    | _ => none
  fromSlot
    | .counter => some .left
    | .arg => some .right
    | .square => some .acc
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def denLink : Link Index.I Port where
  toSlot
    | .src => some .square
    | .out => some .key
    | _ => none
  fromSlot
    | .square => some .src
    | .key => some .out
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def incLink : Link Counter.I Port where
  toSlot
    | .number => some .counter
    | .dst => some .back
    | _ => none
  fromSlot
    | .counter => some .number
    | .back => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def emitLink : Link Emit.I Port where
  toSlot
    | .key => some .key
    | .residue => some .res
    | .dst => some .back
    | _ => none
  fromSlot
    | .key => some .key
    | .res => some .residue
    | .back => some .dst
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def seedLink : Link Mod.Inv.Seed.Stack Port where
  toSlot
    | .modulus => some .modulus
    | .one => some .one
    | .zero => some .zero
    | _ => none
  fromSlot
    | .modulus => some .modulus
    | .one => some .one
    | .zero => some .zero
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def subLink : Link Mod.Sub.Port Port where
  toSlot
    | .x => some .zero
    | .y => some .one
    | .n => some .modulus
    | .r => some .res
  fromSlot
    | .zero => some .x
    | .one => some .y
    | .modulus => some .n
    | .res => some .r
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def padLink : Link Pad.Stack Port where
  toSlot
    | .src => some .key
    | .skeleton => some .width
    | _ => none
  fromSlot
    | .key => some .src
    | .width => some .skeleton
    | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def tabLink : Link Bool Port where
  toSlot | false => some .back | true => some .table
  fromSlot | .back => some false | .table => some true | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def signLink : Link Bool Port where
  toSlot | false => some .back | true => some .sign
  fromSlot | .back => some false | .sign => some true | _ => none
  forward := by intro i j h;cases i <;> cases h <;> rfl
  backward := by intro j i h;cases j <;> cases h <;> rfl

def dropLink : Link Unit Port where
  toSlot _ := some .back
  fromSlot | .back => some () | _ => none
  forward := by intro i j h;cases i;cases h;rfl
  backward := by intro j i h;cases j <;> cases h; rfl

def get := parseLink.call Parse.rule .read .done Parse.stopped
def rem := remLink.subcall Mod.Rem.block
def copy : Block Port := Block.copy .counter .arg (by decide)
def square := squareLink.call (Rect.rule false) .seed .done (Rect.stopped false)
def key := denLink.call DenIndex.rule .first .done DenIndex.stopped
def inc := incLink.call Counter.rule (.carry true) .done Counter.stopped
def emit := emitLink.call Header.code (.inl false) (.inr .done) Header.code_stopped
def parse := (get.seq rem).seq (Block.clear .arg)
def pair := ((copy.seq square).seq (Block.clear .arg)).seq key
def row := ((parse.seq pair).seq inc).seq emit
def start : Block Port := Block.copy .width .counter (by decide)
def send := tabLink.call Flip.rule false true Flip.stopped
def table := ((start.seq (row.loop .src)).seq (Block.clear .counter)).seq send

def seed := seedLink.call Mod.Inv.Seed.rule (.scan true) .done Mod.Inv.Seed.stopped
def sub := subLink.subcall Mod.Sub.block
def neg := ((seed.seq sub).seq (Block.clear .zero)).seq (Block.clear .one)
def initKey : Block Port := Block.copy .width .key (by decide)
def pad := padLink.call Pad.rule .start .done Pad.stopped
def drop := dropLink.call Skip.rule .take .done Skip.stopped
def flip := signLink.call Flip.rule false true Flip.stopped
def sign := (((neg.seq (initKey.seq pad)).seq emit).seq drop).seq flip
def program := table.seq sign

end Prepare
end BitTape.Rational.Build
#print axioms BitTape.Rational.Build.Prepare.program
