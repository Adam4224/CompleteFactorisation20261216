module

public import BitTapeFieldCore

@[expose] public section

/-! Compute the true length, trimmed polynomial and highest nonzero
coefficient in linear time. An all-zero polynomial has no leading word.
The untrimmed input is returned even in that case. -/
namespace BitTape.Degree
open SparseRecoveryCodec (PolyTape Code)
open SparseRecoveryEuclid (trim)
open BitTape.Field (word poly)

abbrev L := List Cell
inductive Stack where
  | src | size | trimmed | lead | work
  deriving DecidableEq

instance : Fintype Stack :=
  ⟨{.src,.size,.trimmed,.lead,.work},by intro i; cases i <;> simp⟩

def bank {α : Type} (a n b c t : α) : Stack → α
  | .src => a
  | .size => n
  | .trimmed => b
  | .lead => c
  | .work => t

def setup (a n b c : L) := bank a n b c []

inductive PC where
  | reverse | fetch | scan (zero : Bool) | drop | rewind | send | done
  deriving Fintype, DecidableEq

def start : PC := .reverse
def done : PC := .done
def idle : Stack → Cmd Cell := fun _ => .stay
def recover (c : Cell) : Stack → Cmd Cell := bank (.push c) .stay .stay (.push c) .pop

def rule : Rule Stack Cell PC
  | .reverse,h =>
    match h .src with
    | some c => (.reverse, bank .pop .stay .stay .stay (.push c))
    | none => (.fetch,idle)
  | .fetch,h =>
    match h .work with
    | none => (.done,idle)
    | some c => (.scan true,recover c)
  | .scan zero,h =>
    match h .work with
    | some (.bit b) => (.scan (zero && !b),recover (.bit b))
    | _ => (if zero then .drop else .rewind,idle)
  | .drop,h =>
    match h .lead with
    | some _ => (.drop,bank .stay .stay .stay .pop .stay)
    | none => (.fetch,idle)
  | .rewind,h =>
    match h .src with
    | some c => (if c = .last then .send else .rewind,bank .pop .stay .stay .stay (.push c))
    | none => (.done,idle)
  | .send,h =>
    match h .work with
    | none => (.done,idle)
    | some c => (.send,bank (.push c) (if c=.last then .push .mark else .stay)
        (.push c) .stay .pop)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule done := fun _ => rfl

variable {k : ℕ}
def peak (a : PolyTape k) : L :=
  if (trim a).isEmpty then [] else word ((trim a).getD ((trim a).length-1) 0)

def price (k n : ℕ) := 10*(n+1)*(k+2)

abbrev Run := Runs rule

end BitTape.Degree
