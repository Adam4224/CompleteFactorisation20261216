module

public import BitTapeBootCore

@[expose] public section

/-! Count x and y, restore both, then emit y and x in descending
address order. The allocation count is copied only for a non-null
link. The final sweep places x back on its read-only boundary port. -/
namespace BitTape.Boot
open Arena (L Slot value tally record table)
open BitXHeap (Word Program Node Heap boot install logical)
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

inductive Aux where
  | hold | count | scratch
  deriving DecidableEq
instance : Fintype Aux :=
  ⟨{.hold,.count,.scratch},by intro i;cases i <;> simp⟩
abbrev Bank := Stack ⊕ Aux

inductive PC where
  | loadX | restoreX | loadY | restoreY | next (isY : Bool) | tag (isY b : Bool)
  | copy (isY : Bool) | returnCount (isY : Bool) | finish | done
  deriving DecidableEq
instance : Fintype PC :=
  ⟨{.loadX,.restoreX,.loadY,.restoreY,.next false,.next true,
    .tag false false,.tag false true,.tag true false,.tag true true,
    .copy false,.copy true,.returnCount false,.returnCount true,.finish,.done},
    by intro i;cases i <;> simp; grind⟩

def idle : Bank → Cmd Cell := fun _ => .stay
def src (isY : Bool) : Bank := .inl (if isY then .y else .x)

def rule : Rule Bank Cell PC
  | .loadX,h =>
    match h (.inl .x) with
    | none => (.restoreX,idle)
    | some z => (.loadX,fun
      | .inl .x => .pop
      | .inr .hold => .push z
      | .inl .number | .inl .top | .inr .count => .push .mark
      | .inl .index => if (h (.inl .y)).isSome then .push .mark else .stay
      | _ => .stay)
  | .restoreX,h =>
    match h (.inr .hold) with
    | none => (.loadY,idle)
    | some z => (.restoreX,fun
      | .inl .x => .push z
      | .inr .hold => .pop
      | _ => .stay)
  | .loadY,h =>
    match h (.inl .y) with
    | none => (.restoreY,idle)
    | some z => (.loadY,fun
      | .inl .y => .pop
      | .inr .hold => .push z
      | .inl .index | .inl .top | .inr .count => .push .mark
      | _ => .stay)
  | .restoreY,h =>
    match h (.inr .hold) with
    | none => (.next true,idle)
    | some z => (.restoreY,fun
      | .inl .y => .push z
      | .inr .hold => .pop
      | _ => .stay)
  | .next y,h =>
    match h (src y) with
    | some (.bit b) => (.tag y b,fun
      | .inl .x => if y then .stay else .pop
      | .inl .y => if y then .pop else .stay
      | .inr .hold => if y then .stay else .push (.bit b)
      | .inr .count => .pop
      | .inl .tag | .inl .left | .inl .right => .push .last
      | _ => .stay)
    | _ => if y then (.next false,idle) else (.finish,fun
      | .inl .tag | .inl .left | .inl .right => .push .last
      | _ => .stay)
  | .tag y b,h =>
    (if (h (src y)).isSome then .copy y else .next y,fun
      | .inl .tag => if b then .push .mark else .stay
      | _ => .stay)
  | .copy y,h =>
    match h (.inr .count) with
    | none => (.returnCount y,idle)
    | some _ => (.copy y,fun
      | .inr .count => .pop
      | .inr .scratch | .inl .left => .push .mark
      | _ => .stay)
  | .returnCount y,h =>
    match h (.inr .scratch) with
    | none => (.next y,idle)
    | some _ => (.returnCount y,fun
      | .inr .scratch => .pop
      | .inr .count => .push .mark
      | _ => .stay)
  | .finish,h =>
    match h (.inr .hold) with
    | none => (.done,idle)
    | some z => (.finish,fun
      | .inr .hold => .pop
      | .inl .x => .push z
      | _ => .stay)
  | .done,_ => (.done,idle)

theorem stopped : Stopped rule .done := fun _ => rfl
abbrev Run := Runs rule
def program : Block Stack where
  Aux := Aux
  PC := PC
  rule := rule
  start := .loadX
  done := .done
  stopped := stopped

def st (x y : L) (a i t : ℕ) (z : Columns) (u : L) (p q : ℕ) : Store Bank Cell
  | .inl j => setup x y (tally a) (tally i) (tally t) (z .tag) (z .left) (z .right) j
  | .inr .hold => u
  | .inr .count => tally p
  | .inr .scratch => tally q

theorem st_fill (x y : L) (a i t : ℕ) (z : Columns) :
    st x y a i t z [] 0 0 = Block.fill Aux
      (setup x y (tally a) (tally i) (tally t) (z .tag) (z .left) (z .right)) := by
  funext j;rcases j with j|j <;> first | rfl | (cases j <;> rfl)

end BitTape.Boot
#print axioms BitTape.Boot.program
