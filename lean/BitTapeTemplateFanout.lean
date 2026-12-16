module

public import BitTapeRecord

@[expose] public section

/-! Read a unary tape once to fill two or three output tapes, then
restore the input without examining the generated templates. -/
namespace BitTape.Template.Fanout

inductive Stack where
  | src
  | saved
  | first
  | second
  | third
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src,.saved,.first,.second,.third}
  complete i := by cases i <;> simp

inductive PC where
  | start
  | scan
  | duplicate
  | restore
  | done
  deriving DecidableEq

instance : Fintype PC where
  elems := {.start,.scan,.duplicate,.restore,.done}
  complete q := by cases q <;> simp

def store (x s a b c : List Cell) : Store Stack Cell
  | .src => x
  | .saved => s
  | .first => a
  | .second => b
  | .third => c

def actions (x s a b c : Cmd Cell) : Stack → Cmd Cell
  | .src => x
  | .saved => s
  | .first => a
  | .second => b
  | .third => c

def copies (twice : Bool) : ℕ := if twice then 2 else 1

def rule (value : Cell) (twice third footer : Bool) : Rule Stack Cell PC
  | .start, _ => (.scan, actions .stay .stay .stay .stay (if footer then .push .last else .stay))
  | .scan, v =>
    match v .src with
    | none => (.restore, fun _ => .stay)
    | some c =>
      (if twice then .duplicate else .scan,
        actions .pop (.push c) (.push value) (.push value) (if third then .push value else .stay))
  | .duplicate, _ => (.scan, actions .stay .stay .stay (.push value) .stay)
  | .restore, v =>
    match v .saved with
    | none => (.done, fun _ => .stay)
    | some c => (.restore, actions (.push c) .pop .stay .stay .stay)
  | .done, _ => (.done, fun _ => .stay)

theorem stopped (value : Cell) (twice third footer : Bool) : Stopped (rule value twice third footer) .done := fun _ => rfl

private theorem scan_cell (value cell : Cell) (twice third footer : Bool) (x s a b c : List Cell) :
    Runs (rule value twice third footer) .scan (store (cell :: x) s a b c)
      .scan (store x (cell :: s) (value :: a) (if twice then value :: value :: b else value :: b)
        (if third then value :: c else c)) (copies twice) := by
  cases twice with
  | false => cases third <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | true =>
    have one : Runs (rule value true third footer) .scan (store (cell :: x) s a b c) .duplicate
        (store x (cell :: s) (value :: a) (value :: b) (if third then value :: c else c)) 1 := by
      cases third <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
    have two : Runs (rule value true third footer) .duplicate
        (store x (cell :: s) (value :: a) (value :: b) (if third then value :: c else c))
        .scan (store x (cell :: s) (value :: a) (value :: value :: b) (if third then value :: c else c)) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    exact one.trans two

private theorem sweep (value : Cell) (twice third footer : Bool) (x s a b c : List Cell) :
    Runs (rule value twice third footer) .scan (store x s a b c) .restore
      (store [] (x.reverse ++ s) (List.replicate x.length value ++ a)
        (List.replicate (copies twice*x.length) value ++ b) (if third then List.replicate x.length value ++ c else c))
      (copies twice*x.length+1) := by
  induction x generalizing s a b c with
  | nil => cases third <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons cell x ih =>
    have h := (scan_cell value cell twice third footer x s a b c).trans
      (ih (cell :: s) (value :: a) (if twice then value :: value :: b else value :: b) (if third then value :: c else c))
    have ticks : copies twice+(copies twice*x.length+1)=copies twice*x.length+(copies twice+1) := by omega
    rw [ticks] at h
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one,List.replicate_succ',List.replicate_add,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    cases twice <;> cases third <;>
      simpa only [copies,Bool.false_eq_true,ite_true,ite_false,List.replicate_succ,List.replicate_zero,List.nil_append,
        List.cons_append,Nat.add_assoc] using h

private theorem rewind (value : Cell) (twice third footer : Bool) (x s a b c : List Cell) :
    Runs (rule value twice third footer) .restore (store x s a b c) .done
      (store (s.reverse ++ x) [] a b c) (s.length+1) := by
  induction s generalizing x with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons u s ih =>
    have one : Runs (rule value twice third footer) .restore (store x (u :: s) a b c) .restore
        (store (u :: x) s a b c) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (u :: x))

def price (twice : Bool) (len : ℕ) := (copies twice+1)*len+3

theorem runs (value : Cell) (twice third footer : Bool) (x : List Cell) :
    Runs (rule value twice third footer) .start (store x [] [] [] []) .done
      (store x [] (List.replicate x.length value) (List.replicate (copies twice*x.length) value)
        (if third then List.replicate x.length value ++ (if footer then [.last] else []) else if footer then [.last] else []))
      (price twice x.length) := by
  let z := (if footer then [Cell.last] else [])
  have first : Runs (rule value twice third footer) .start (store x [] [] [] []) .scan (store x [] [] [] z) 1 := by
    cases footer <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  have middle := sweep value twice third footer x [] [] [] z
  simp only [List.append_nil] at middle
  have last := rewind value twice third footer [] x.reverse (List.replicate x.length value)
    (List.replicate (copies twice*x.length) value) (if third then List.replicate x.length value ++ z else z)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at last
  exact ((first.trans middle).trans last).mono (by simp only [price,Nat.add_mul,one_mul]; omega)

end BitTape.Template.Fanout
