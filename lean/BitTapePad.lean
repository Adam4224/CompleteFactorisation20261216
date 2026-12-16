module

public import BitTapeRecord
public import BitTapeCompile

@[expose] public section

/-! Append the retained skeleton and restore it for the next pass.
Each rule step moves at most one symbol per tape. -/
namespace BitTape.Pad

inductive Stack where
  | src
  | skeleton
  | temp
  | save
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src, .skeleton, .temp, .save}
  complete s := by cases s <;> simp

inductive PC where
  | start
  | copy
  | unwind
  | restore
  | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start, .copy, .unwind, .restore, .done}
  complete q := by cases q <;> simp

def store (x y t s : List Cell) : Store Stack Cell
  | .src => x
  | .skeleton => y
  | .temp => t
  | .save => s

def actions (x y t s : Cmd Cell) : Stack → Cmd Cell
  | .src => x
  | .skeleton => y
  | .temp => t
  | .save => s

def rule : Rule Stack Cell PC
  | .start, v =>
    match v .src with
    | none => (.copy, fun _ => .stay)
    | some c => (.start, actions .pop .stay (.push c) .stay)
  | .copy, v =>
    match v .skeleton with
    | none => (.unwind, fun _ => .stay)
    | some c => (.copy, actions .stay .pop (.push c) (.push c))
  | .unwind, v =>
    match v .temp with
    | none => (.restore, fun _ => .stay)
    | some c => (.unwind, actions (.push c) .stay .pop .stay)
  | .restore, v =>
    match v .save with
    | none => (.done, fun _ => .stay)
    | some c => (.restore, actions .stay (.push c) .stay .pop)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

private theorem copy_src (x y t s : List Cell) :
    Runs rule .start (store x y t s) .copy (store [] y (x.reverse ++ t) s) (x.length+1) := by
  induction x generalizing t with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .start (store (c :: cs) y t s) .start (store cs y (c :: t) s) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm 1] using one.trans (ih (c :: t))

private theorem copy_skeleton (y x t s : List Cell) :
    Runs rule .copy (store x y t s) .unwind
      (store x [] (y.reverse ++ t) (y.reverse ++ s)) (y.length+1) := by
  induction y generalizing t s with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .copy (store x (c :: cs) t s) .copy (store x cs (c :: t) (c :: s)) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm 1] using
      one.trans (ih (c :: t) (c :: s))

private theorem unwind (t x y s : List Cell) :
    Runs rule .unwind (store x y t s) .restore (store (t.reverse ++ x) y [] s) (t.length+1) := by
  induction t generalizing x with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .unwind (store x y (c :: cs) s) .unwind (store (c :: x) y cs s) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm 1] using one.trans (ih (c :: x))

private theorem restore (s x y t : List Cell) :
    Runs rule .restore (store x y t s) .done (store x (s.reverse ++ y) t []) (s.length+1) := by
  induction s generalizing y with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .restore (store x y t (c :: cs)) .restore (store x (c :: y) t cs) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_left_comm 1] using one.trans (ih (c :: y))

theorem runs (x y : List Cell) :
    Runs rule .start (store x y [] []) .done (store (x ++ y) y [] []) (2*x.length+3*y.length+4) := by
  have a := copy_src x y [] []
  have b := copy_skeleton y [] x.reverse []
  have c := unwind (y.reverse ++ x.reverse) [] [] y.reverse
  have d := restore y.reverse (x ++ y) [] []
  simp only [List.append_nil, List.reverse_append, List.reverse_reverse,
    List.length_append, List.length_reverse] at a b c d
  exact (((a.trans b).trans c).trans d).mono (by omega)

theorem halts (x y : List Cell) (p : ℕ) (stream : Stream) :
    (compile rule .done).Halts stream (enter .start (store x y [] []) p)
      (enter .done (store (x ++ y) y [] []) p) (2*(2*x.length+3*y.length+4)) :=
  (runs x y).halts stopped p stream

end BitTape.Pad
#print axioms BitTape.Pad.runs
#print axioms BitTape.Pad.halts
