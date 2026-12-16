module

public import BitTapeScaleMathBits
public import BitTapeScaleRunCore

@[expose] public section

/-! The column generator uses one stack per stream, an undo stack for
each input, two buffers for one field element, a unary counter, and
a reversed output. All actions consume at most one cell per stack. -/
namespace BitTape.Column
open BitTape.ScaleMath (feedback taps)
open BitTape.Sparse (encode)
open SparseBitPolynomial (Word)
open SparseSequentialBits (Tape)

inductive Stack where
  | src | mod | srcRev | modRev | work | tmp | fuel | acc | dst
  deriving DecidableEq, Repr

instance : Fintype Stack :=
  ⟨{.src,.mod,.srcRev,.modRev,.work,.tmp,.fuel,.acc,.dst},by intro s; cases s <;> simp⟩

inductive PC where
  | start | turn | test | emit | shift (r : Bool) | back | erase | rewind | unwind | done
  deriving Fintype, DecidableEq, Repr

abbrev L := List Cell

def bank {α : Type} (s m a b x y n z o : α) : Stack → α
  | .src => s
  | .mod => m
  | .srcRev => a
  | .modRev => b
  | .work => x
  | .tmp => y
  | .fuel => n
  | .acc => z
  | .dst => o

def source {k : ℕ} (d : Tape k) := d.flatMap (fun a=>ScaleRun.maskRow (encode a.2))
def modulus (k : ℕ) (f : Word) := bits (taps k f)
def setup (s m o : L) := bank s m [] [] [] [] [] [] o
def idle : Stack → Cmd Cell := fun _=>.stay

def headbit : Option Cell → Bool
  | some (.bit b) => b
  | _ => false

def rule : Rule Stack Cell PC
  | .start,h =>
    match h .src with
    | none => (.rewind,idle)
    | some .last =>
      (.turn,bank .pop .stay (.push .last) .stay .stay .stay .stay .stay .stay)
    | some c =>
      (.start,bank .pop .stay (.push c) .stay .stay (.push c) (.push .mark) .stay .stay)
  | .turn,h =>
    match h .tmp with
    | none => (.test,idle)
    | some c => (.turn,bank .stay .stay .stay .stay (.push c) .pop .stay .stay .stay)
  | .test,h =>
    match h .fuel with
    | none => (.erase,bank .stay .stay .stay .stay .stay .stay .stay (.push .mark) .stay)
    | some _ => (.emit,bank .stay .stay .stay .stay .stay .stay .pop .stay .stay)
  | .emit,h =>
    match h .work with
    | none => (.shift (headbit (h .tmp)),bank .stay .stay .stay .stay .stay .pop .stay (.push .last) .stay)
    | some c => (.emit,bank .stay .stay .stay .stay .pop (.push c) .stay (.push c) .stay)
  | .shift r,h =>
    match h .mod with
    | none => (.back,idle)
    | some c =>
      let d := feedback r (headbit (some c)) (headbit (h .tmp))
      (.shift r,bank .stay .pop .stay (.push c) (.push (.bit d)) .pop .stay .stay .stay)
  | .back,h =>
    match h .modRev with
    | none => (.test,idle)
    | some c => (.back,bank .stay (.push c) .stay .pop .stay .stay .stay .stay .stay)
  | .erase,h =>
    match h .work with
    | none => (.start,idle)
    | some _ => (.erase,bank .stay .stay .stay .stay .pop .stay .stay .stay .stay)
  | .rewind,h =>
    match h .srcRev with
    | none => (.unwind,idle)
    | some c => (.rewind,bank (.push c) .stay .pop .stay .stay .stay .stay .stay .stay)
  | .unwind,h =>
    match h .acc with
    | none => (.done,idle)
    | some c => (.unwind,bank .stay .stay .stay .stay .stay .stay .stay .pop (.push c))
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _=>rfl

abbrev Run := Runs rule

def cost (k n : ℕ) := (n+1)*(20*(k+1)^2+20)

end BitTape.Column
