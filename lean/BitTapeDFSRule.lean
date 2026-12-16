module

public import BitTapeDFSBase
public import BitTapeDFSLoop
public import BitTapeSweep
public import BitZOutput

@[expose] public section

/-! A constant number of public scratch stacks supports arbitrary
depth. Pending numbers are reversed and delimited. The output buffer
receives the serial code backwards for a single final reversal. -/
namespace BitTape.DFS
open Compact (bin)
open BitXHeap (Word)

inductive Extra where
  | original | output | pending | buffer
  deriving DecidableEq
instance : Fintype Extra :=
  ⟨{.original,.output,.pending,.buffer},by intro i; cases i <;> simp⟩
abbrev Stack := Port ⊕ Extra
def st (s x a b p r o : L) : Store Stack Cell
  | .inl j => setup x a b j
  | .inr .original => s
  | .inr .output => o
  | .inr .pending => p
  | .inr .buffer => r

def idle (s p r : L) := st s [] [] [] p r []
def call (s p r : L) (n : ℕ) := st s (bin n) [] [] p r []
def record (n : ℕ) := (bin n).reverse ++ [.last]
def serial (ps : List ℕ) := bits (BitZOutput.write ps)

inductive PC where
  | first | save | rewind | pop | branch | emit | digit (b : Bool) | clear
  | right | left | drain | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.first,.save,.rewind,.pop,.branch,.emit,.digit false,.digit true,.clear,.right,.left,.drain,.done},
    by intro i; cases i with
    | digit b => cases b <;> simp
    | _ => simp⟩

abbrev Op := Cmd Cell
def cmd (s x a b p r o : Op) : Stack → Op
  | .inl .input => x
  | .inl .left => a
  | .inl .right => b
  | .inr .original => s
  | .inr .output => o
  | .inr .pending => p
  | .inr .buffer => r
def stay : Stack → Op := fun _ => .stay

def rule : Rule Stack Cell PC
  | .first,_ => (.save,cmd .stay .stay .stay .stay (.push .last) .stay .stay)
  | .save,v =>
    match v (.inr .original) with
    | some c => (.save,cmd .pop (.push c) .stay .stay (.push c) .stay .stay)
    | none => (.rewind,stay)
  | .rewind,v =>
    match v (.inl .input) with
    | some c => (.rewind,cmd (.push c) .pop .stay .stay .stay .stay .stay)
    | none => (.done,stay)
  | .pop,v =>
    match v (.inr .pending) with
    | some (.bit b) => (.pop,cmd .stay (.push (.bit b)) .stay .stay .pop .stay .stay)
    | _ => (.done,cmd .stay .stay .stay .stay .pop .stay .stay)
  | .branch,v =>
    if (v (.inl .left)).isSome then (.clear,stay) else (.emit,stay)
  | .emit,v =>
    match v (.inl .input) with
    | some (.bit b) => (.digit b,cmd .stay .pop .stay .stay .stay (.push (.bit true)) .stay)
    | _ => (.done,cmd .stay .stay .stay .stay .stay (.push (.bit false)) .stay)
  | .digit b,_ => (.emit,cmd .stay .stay .stay .stay .stay (.push (.bit b)) .stay)
  | .clear,v =>
    if (v (.inl .input)).isSome then (.clear,cmd .stay .pop .stay .stay .stay .stay .stay)
    else (.right,cmd .stay .stay .stay .stay (.push .last) .stay .stay)
  | .right,v =>
    match v (.inl .right) with
    | some c => (.right,cmd .stay .stay .stay .pop (.push c) .stay .stay)
    | none => (.left,cmd .stay .stay .stay .stay (.push .last) .stay .stay)
  | .left,v =>
    match v (.inl .left) with
    | some c => (.left,cmd .stay .stay .pop .stay (.push c) .stay .stay)
    | none => (.done,stay)
  | .drain,v =>
    match v (.inr .buffer) with
    | some c => (.drain,cmd .stay .stay .stay .stay .stay .pop (.push c))
    | none => (.done,stay)
  | .done,_ => (.done,stay)

theorem stopped : Stopped rule .done := fun _ => rfl
abbrev Run := Runs rule
def action (q : PC) := (Sweep.identity _).call rule q .done stopped

theorem act {q : PC} {m s : Store Stack Cell} {n : ℕ} (h : Run q m .done s n) :
    (action q).Exec m s n :=
  (Sweep.identity Stack).invoke stopped h (fun _ => rfl) (fun _ => rfl) (by intro i e;cases e)

end BitTape.DFS
