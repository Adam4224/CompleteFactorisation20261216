module

public import BitTapeScaleMathPrepare
public import BitTapeScaleRun
public import BitTapeRepeat

@[expose] public section

/-! Single-field arithmetic ports. A coefficient is its low-to-high
binary encoding terminated by last. A polynomial lists its coefficients
in increasing degree order. A blank means there are no more coefficients. -/
namespace BitTape.Field
open SparseRecoveryCodec (Code PolyTape)
open SparseBitPolynomial (Word)
open SparseSequentialBits (Tape)
open BitTape.Sparse (encode)
variable {k : ℕ}

def word (x : Code k) := ScaleRun.maskRow (encode x)
def poly (xs : PolyTape k) := xs.flatMap word
def literal := FieldWord.literal

@[simp] theorem word_length (x : Code k) : (word x).length = k+1 := by
  simp [word,ScaleRun.maskRow,bits]

@[simp] theorem poly_length (xs : PolyTape k) : (poly xs).length = xs.length*(k+1) := by
  induction xs with
  | nil => simp [poly]
  | cons x xs ih =>
    change (word x ++ poly xs).length = _
    rw [List.length_append,word_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem literal_length (f : Word) : (literal f).length = f.length := by
  simp [literal,FieldWord.literal,bits]

theorem word_source (x : Code k) : Column.source [(0,x)] = word x := by
  simp only [Column.source,word,List.flatMap_cons,List.flatMap_nil,List.append_nil]

def framed (a : List Cell) : List Cell := .mark :: .sep :: a

theorem frame_eq (x : Code k) : output 0 [(0, encode x)] = framed (word x) := by
  change ready 0 (0, encode x) ++ [] = _
  rw [List.append_nil]
  rfl

end BitTape.Field

namespace BitTape.FieldMul
open BitTape.Field
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

inductive Stack where
  | literal | left | right | dst | masks
  | aux0 | aux1 | aux2 | aux3 | aux4 | aux5
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.literal,.left,.right,.dst,.masks,.aux0,.aux1,.aux2,.aux3,.aux4,.aux5},
    by intro i; cases i <;> simp⟩

abbrev L := List Cell

def hold (f a b m z : L) : Store Stack Cell
  | .literal => f
  | .left => a
  | .right => b
  | .dst => z
  | .masks => m
  | _ => []

def setup (f a b z : L) := hold f a b [] z

def prepare : Ports MaskPrepare.Stack Stack where
  slot
    | none => .literal
    | some .src => .left
    | some .dst => .masks
    | some .mod => .dst
    | some .srcRev => .aux0
    | some .modRev => .aux1
    | some .work => .aux2
    | some .tmp => .aux3
    | some .fuel => .aux4
    | some .acc => .aux5
  owner
    | .literal => some none
    | .left => some (some .src)
    | .masks => some (some .dst)
    | .dst => some (some .mod)
    | .aux0 => some (some .srcRev)
    | .aux1 => some (some .modRev)
    | .aux2 => some (some .work)
    | .aux3 => some (some .tmp)
    | .aux4 => some (some .fuel)
    | .aux5 => some (some .acc)
    | .right => none
  own := by rintro (_|i); rfl; cases i <;> rfl
  unique := by
    rintro j (_|i) h
    · cases j <;> first | rfl | contradiction
    · cases j <;> cases i <;> first | rfl | contradiction

def scale : Ports ScaleRun.Stack Stack where
  slot
    | .rows => .right
    | .masks => .masks
    | .oldRows => .aux0
    | .oldMasks => .aux1
    | .buffer => .aux2
    | .result => .dst
  owner
    | .right => some .rows
    | .masks => some .masks
    | .aux0 => some .oldRows
    | .aux1 => some .oldMasks
    | .aux2 => some .buffer
    | .dst => some .result
    | _ => none
  own := by intro i; cases i <;> rfl
  unique := by intro j i h; cases j <;> cases i <;> first | rfl | contradiction

theorem prepare_put (f a b m : L) :
    prepare.put (setup f a b []) (MaskPrepare.setup a f m) = hold f a b m [] := by
  funext i; cases i <;> rfl

theorem scale_put (f a b m z : L) :
    scale.put (setup f a [] []) (ScaleRun.setup b m z) = hold f a b m z := by
  funext i; cases i <;> rfl

end BitTape.FieldMul
