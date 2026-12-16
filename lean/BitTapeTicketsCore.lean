module

public import BitTapeZeroBits
public import BitTapeLookupTickets
public import BitTapeFieldCore

@[expose] public section

/-! Add a positional binary ticket to each ID. During the ticket scan
the old key is emitted while the next key is built with a single carry. -/
namespace BitTape.Tickets
open ScaleRun (maskRow)
open BitTape.Zero (bump bump_low low_zero)
open Lookup (requests)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

abbrev L := List Cell

def template (w : ℕ) := bits (List.replicate w false)
def plain (w : ℕ) (ids : List ℕ) := ids.flatMap fun i=>maskRow (low i w)

inductive Stack where
  | src | counter | dst | save | carry | out
  deriving DecidableEq
instance : Fintype Stack := ⟨{.src,.counter,.dst,.save,.carry,.out},by intro i; cases i <;> simp⟩

def bank {α : Type} (x q y s t o : α) : Stack → α
  | .src => x
  | .counter => q
  | .dst => y
  | .save => s
  | .carry => t
  | .out => o

def setup (x q y : L) : Store Stack Cell := bank x q y [] [] []

inductive PC where
  | scan | sep | count (c : Bool) | back | clear | restore | output | done
  deriving DecidableEq, Fintype

def start := PC.scan
def done := PC.done
def idle : Stack → Cmd Cell := fun _=>.stay

def rule : Rule Stack Cell PC
  | .scan,h =>
    match h .src with
    | none => (.clear,idle)
    | some .last => (.sep,bank .pop .stay .stay (.push .last) .stay (.push .mark))
    | some c => (.scan,bank .pop .stay .stay (.push c) .stay (.push c))
  | .sep,_ => (.count true,bank .stay .stay .stay .stay .stay (.push .sep))
  | .count c,h =>
    match h .counter with
    | some (.bit b) =>
      (.count (b && c),bank .stay .pop .stay .stay (.push (.bit (b != c))) (.push (.bit b)))
    | _ => (.back,bank .stay .stay .stay .stay .stay (.push .last))
  | .back,h =>
    match h .carry with
    | some c => (.back,bank .stay (.push c) .stay .stay .pop .stay)
    | none => (.scan,idle)
  | .clear,h =>
    match h .counter with
    | some _ => (.clear,bank .stay .pop .stay .stay .stay .stay)
    | none => (.restore,idle)
  | .restore,h =>
    match h .save with
    | some c => (.restore,bank (.push c) .stay .stay .pop .stay .stay)
    | none => (.output,idle)
  | .output,h =>
    match h .out with
    | some c => (.output,bank .stay .stay (.push c) .stay .stay .pop)
    | none => (.done,idle)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule done := fun _=>rfl

theorem copy (v : List Bool) (x q s o : L) :
    Runs rule .scan (bank (maskRow v++x) q [] s [] o)
      .sep (bank x q [] ((maskRow v).reverse++s) [] (.mark::((bits v).reverse++o)))
      (v.length+1) := by
  induction v generalizing s o with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b v ih =>
    simp only [ScaleRun.mask_cons,bits,List.map_cons,List.length_cons,List.cons_append,
      List.reverse_cons,List.append_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit b::s) (.bit b::o))).mono (by omega)

theorem count (v : List Bool) (x s t o : L) (c : Bool) :
    Runs rule (.count c) (bank x (bits v) [] s t o) .back
      (bank x [] [] s ((bits (bump c v)).reverse++t) (.last::((bits v).reverse++o)))
      (v.length+1) := by
  induction v generalizing t o c with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b v ih =>
    simp only [bump,bits,List.map_cons,List.length_cons,List.cons_append,
      List.reverse_cons,List.append_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans
      (ih (.bit (b != c)::t) (.bit b::o) (b && c))).mono (by omega)

theorem back (x q s t o : L) :
    Runs rule .back (bank x q [] s t o) .scan
      (bank x (t.reverse++q) [] s [] o) (t.length+1) := by
  induction t generalizing q with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons b t ih =>
    simp only [List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (b::q))).mono (by omega)

theorem one (w i j : ℕ) (x s o : L) :
    Runs rule start (bank (maskRow (low i w)++x) (bits (low j w)) [] s [] o)
      start (bank x (bits (low (j+1) w)) [] ((maskRow (low i w)).reverse++s) []
        ((pack (low i w) [] (low j w)).reverse++o)) (3*w+4) := by
  let z := (maskRow (low i w)).reverse++s
  let a := Cell.mark::((bits (low i w)).reverse++o)
  let b := Cell.last::((bits (low j w)).reverse++ .sep::a)
  have t := copy (low i w) x (bits (low j w)) s o
  have p : Runs rule .sep (bank x (bits (low j w)) [] z [] a)
      (.count true) (bank x (bits (low j w)) [] z [] (.sep::a)) 1 :=
    .one rfl (by intro k;cases k <;> rfl)
  have u := count (low j w) x z [] (.sep::a) true
  rw [bump_low,Bool.toNat_true,List.append_nil] at u
  have r := back x [] z (bits (low (j+1) w)).reverse b
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  have eq : (pack (low i w) [] (low j w)).reverse++o=b := by
    simp [pack,bits,b,a,List.reverse_append,List.append_assoc]
  rw [eq]
  exact (((t.trans p).trans u).trans r).mono (by simp [bits,low]; omega)

end BitTape.Tickets
#print axioms BitTape.Tickets.one
