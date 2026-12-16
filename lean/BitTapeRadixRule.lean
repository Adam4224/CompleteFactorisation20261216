module

public import BitTapeRecord

@[expose] public section

/-! The controller has one saved bit. The record delimiters govern the
three loops, so neither the key width nor a counter is in the program. -/
namespace BitTape.StableRadix

inductive Stack where
  | src
  | zero
  | one
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src, .zero, .one}
  complete s := by cases s <;> simp

inductive PC where
  | start
  | next
  | todo (b : Bool)
  | insert (b : Bool)
  | body (b : Bool)
  | drain (b : Bool)
  | done
  deriving Fintype, DecidableEq

def store (src zero one : List Cell) : Store Stack Cell
  | .src => src
  | .zero => zero
  | .one => one

def bucketStack : Bool → Stack
  | false => .zero
  | true => .one

def orient (b : Bool) (src dst spare : List Cell) : Store Stack Cell :=
  if b then store src spare dst else store src dst spare

def changeHeads (source target : Stack) (read write : Cmd Cell) : Stack → Cmd Cell :=
  fun s => if s = source then read else if s = target then write else .stay

def move (source target : Stack) (c : Cell) : Stack → Cmd Cell :=
  changeHeads source target .pop (.push c)

def startRecord (b : Bool) : PC := if b then .start else .next

def readRecord (empty : PC) (v : View Stack Cell) : PC × (Stack → Cmd Cell) :=
  match v .src with
  | some (.bit b) => (.todo b, fun s => if s = .src then .pop else .stay)
  | _ => (empty, fun _ => .stay)

def afterDrain : Bool → PC
  | true => .drain false
  | false => .start

def rule : Rule Stack Cell PC
  | .start, v => readRecord .done v
  | .next, v => readRecord (.drain true) v
  | .todo b, v =>
    match v .src with
    | some (.bit c) => (.todo b, move .src (bucketStack b) (.bit c))
    | some .mark => (.insert b, move .src (bucketStack b) .mark)
    | _ => (.done, fun _ => .stay)
  | .insert b, _ => (.body b, changeHeads .src (bucketStack b) .stay (.push (.bit b)))
  | .body b, v =>
    match v .src with
    | none => (.done, fun _ => .stay)
    | some .last => (.next, move .src (bucketStack b) .last)
    | some c => (.body b, move .src (bucketStack b) c)
  | .drain b, v =>
    match v (bucketStack b) with
    | none => (afterDrain b, fun _ => .stay)
    | some c => (.drain b, move (bucketStack b) .src c)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

namespace Control

variable {src dst spare : List Cell} {b a : Bool} {c : Cell}

theorem enter (first b : Bool) :
    Runs rule (startRecord first) (orient b (.bit b :: src) dst spare)
      (.todo b) (orient b src dst spare) 1 := by
  cases first <;> cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem copy_todo : Runs rule (.todo b) (orient b (.bit a :: src) dst spare)
    (.todo b) (orient b src (.bit a :: dst) spare) 1 := by
  cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem copy_mark : Runs rule (.todo b) (orient b (.mark :: src) dst spare)
    (.insert b) (orient b src (.mark :: dst) spare) 1 := by
  cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem insert_bit : Runs rule (.insert b) (orient b src dst spare)
    (.body b) (orient b src (.bit b :: dst) spare) 1 := by
  cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem copy_body (valid : c ≠ .last) : Runs rule (.body b) (orient b (c :: src) dst spare)
    (.body b) (orient b src (c :: dst) spare) 1 := by
  cases c with
  | last => exact False.elim (valid rfl)
  | bit | mark | sep => cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem copy_last : Runs rule (.body b) (orient b (.last :: src) dst spare)
    .next (orient b src (.last :: dst) spare) 1 := by
  cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem drain_cell : Runs rule (.drain b) (orient b src (c :: dst) spare)
    (.drain b) (orient b (c :: src) dst spare) 1 := by
  cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem drain_empty : Runs rule (.drain b) (orient b src [] spare)
    (afterDrain b) (orient b src [] spare) 1 := by
  cases b <;> apply Runs.one rfl <;> intro s <;> cases s <;> rfl

theorem scatter_empty : Runs rule .next (store [] dst spare) (.drain true) (store [] dst spare) 1 :=
  Runs.one rfl (fun s => by cases s <;> rfl)

theorem stop_empty : Runs rule .start (store [] dst spare) .done (store [] dst spare) 1 :=
  Runs.one rfl (fun s => by cases s <;> rfl)

theorem stop_mark : Runs rule .start (store (.mark :: src) dst spare)
    .done (store (.mark :: src) dst spare) 1 :=
  Runs.one rfl (fun s => by cases s <;> rfl)

end Control
end BitTape.StableRadix
