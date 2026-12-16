module

public import BitTapeOrderFieldData
public import BitTapePickPayload
public import BitTapeModUpdate

@[expose] public section

/-! Serialized point selection. Read a unary-tagged binary multiplicity
once per record and use it for all points in that record. -/
namespace BitTape.Order.Expand
open NativeMixedLedger (Archive FieldSlot slotID)
open BitTape.Pick.Content (bundle summary view coordinates line body item seq coords atom_bound many factors atoms)
open BitTape.Order.Stream (L record)
open BitTape.Order.Field (points)
open MainInternalRequestLoop (Atom)
open LiteralPhysicalFieldData (copies)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {raw k : ℕ}

def tally (n : ℕ) : L := List.replicate n .mark

inductive I
 | key | src | dst | saved | tmp | count | spare | buf | rev
 deriving DecidableEq

instance : Fintype I where
  elems := {.key,.src,.dst,.saved,.tmp,.count,.spare,.buf,.rev}
  complete i := by cases i <;> simp

inductive Mode
 | mult | x | y | left (b : Bool) | right (b : Bool)
 deriving DecidableEq, Fintype

inductive PC
 | start | compare | back (ok : Bool) | skip | line | tail
 | tag (t : Mode) | digit (t : Mode)
 | ysign | read | twice | again | restore | atom | clear
 | next | copy | uncopy | drop | reset | factors (b : Bool)
 | reverse | done
 deriving DecidableEq, Fintype

def set {α : Type} (k s d u t n a b o : α) : I → α
 | .key => k
 | .src => s
 | .dst => d
 | .saved => u
 | .tmp => t
 | .count => n
 | .spare => a
 | .buf => b
 | .rev => o

def st (k s o : L) (t : L:=[]) (n : ℕ:=0) (a : ℕ:=0) (b : L:=[]) (u : L:=[]) (d : L:=[]) :=
  set k s d u t (tally n) (tally a) b o
def cmd (s : Cmd Cell := .stay) (t : Cmd Cell := .stay)
    (n : Cmd Cell := .stay) (a : Cmd Cell := .stay)
    (b : Cmd Cell := .stay) (o : Cmd Cell := .stay) :=
  set .stay s .stay .stay t n a b o

def rule : Rule I Cell PC
 | .start,v => if (v .src).isSome then (.compare,cmd .stay) else (.reverse,cmd .stay)
 | .compare,v => match v .key,v .src with
   | none,_ => (.back true,cmd .stay)
   | some (.bit x),some (.bit y) => if x=y then
     (.compare,set .pop .pop .stay (.push (.bit x)) .stay .stay .stay .stay .stay)
     else (.back false,cmd .stay)
   | _,_ => (.back false,cmd .stay)
 | .back b,v => match v .saved with
   | some c => (.back b,set (.push c) .stay .stay .pop .stay .stay .stay .stay .stay)
   | none => (if b then .line else .skip,cmd .stay)
 | .skip,v => match v .src with
   | some (.bit _) => (.skip,cmd .pop)
   | _ => (.start,cmd .pop)
 | .line,v => match v .src with
   | some (.bit true) => (.tag .mult,cmd .pop)
   | _ => (.tail,cmd .pop)
 | .tail,_ => (.start,cmd .pop)
 | .tag t,v => match v .src with
   | some (.bit true) => (.digit t,cmd .pop)
   | _ => match t with
     | .mult => (.read,cmd .pop)
     | .x => (.ysign,cmd .pop (.push .last))
     | .y => (.next,cmd .pop (.push .last))
     | .left b => (.tag (.right b),cmd .pop)
     | .right b => (.factors b,cmd .pop)
 | .ysign,_ => (.tag .y,cmd .stay (.push (.bit false)))
 | .digit t,v => (.tag t,cmd .pop (match t with
    | .left _ | .right _ => .stay
    | _ => .push ((v .src).getD .mark)))
 | .read,v => match v .tmp with
   | some (.bit b) => (.twice,cmd .stay .pop .stay (if b then .push .mark else .stay))
   | _ => (.atom,cmd .stay)
 | .twice,v => if (v .count).isSome then (.again,cmd .stay .stay .pop (.push .mark))
    else (.restore,cmd .stay)
 | .again,_ => (.twice,cmd .stay .stay .stay (.push .mark))
 | .restore,v => if (v .spare).isSome then (.restore,cmd .stay .stay (.push .mark) .pop)
    else (.read,cmd .stay)
 | .atom,v => match v .src with
   | some (.bit true) => (.tag .x,cmd .pop (.push (.bit false)))
   | _ => (.clear,cmd .pop)
 | .clear,v => if (v .count).isSome then (.clear,cmd .stay .stay .pop)
    else (.line,cmd .stay)
 | .next,v => if (v .count).isSome then (.copy,cmd .stay .stay .pop (.push .mark))
    else (.drop,cmd .stay)
 | .copy,v => match v .tmp with
   | some c => (.copy,cmd .stay .pop .stay .stay (.push c))
   | none => (.uncopy,cmd .stay)
 | .uncopy,v => match v .buf with
   | some c => (.uncopy,cmd .stay (.push c) .stay .stay .pop (.push c))
   | none => (.next,cmd .stay)
 | .drop,v => if (v .tmp).isSome then (.drop,cmd .stay .pop)
    else (.reset,cmd .stay)
 | .reset,v => if (v .spare).isSome then (.reset,cmd .stay .stay (.push .mark) .pop)
    else (.factors false,cmd .stay)
 | .factors b,v => match v .src with
   | some (.bit true) => (.tag (.left b),cmd .pop)
   | _ => (if b then .atom else .factors true,cmd .pop)
 | .reverse,v => match v .rev with
   | some c => (.reverse,set .stay .stay (.push c) .stay .stay .stay .stay .stay .pop)
   | none => (.done,cmd .stay)
 | .done,_ => (.done,fun _ => .stay)

abbrev Run := Runs rule
theorem stop : Stopped rule .done := by intro v; rfl

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.stop
