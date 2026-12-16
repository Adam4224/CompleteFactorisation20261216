module

public import BitTapeModRemBlock
public import BitTapeModMount

@[expose] public section

/-! Test a padded low-first word and retain it. The flag is blank
for zero and a single mark otherwise, so a loop may read it directly. -/
namespace BitTape.Gcd.Mark
open BitTape.Pick.Scalar (num)

inductive Stack where
  | input
  | flag
  | temp
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input,.flag,.temp}
  complete i := by cases i <;> simp

inductive PC where
  | scan (found : Bool)
  | rewind (found : Bool)
  | done
  deriving Fintype, DecidableEq

def store (x f t : List Cell) : Store Stack Cell
  | .input => x
  | .flag => f
  | .temp => t

def cmds (x f t : Cmd Cell) : Stack → Cmd Cell
  | .input => x
  | .flag => f
  | .temp => t

def rule : Rule Stack Cell PC
  | .scan found,v =>
    match v .input with
    | some (.bit b) => (.scan (found || b),cmds .pop .stay (.push (.bit b)))
    | _ => (.rewind found,cmds .stay .stay .stay)
  | .rewind found,v =>
    match v .temp with
    | some c => (.rewind found,cmds (.push c) .stay .pop)
    | none => (.done,cmds .stay (if found then .push .mark else .stay) .stay)
  | .done,_ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def flag (a : ℕ) : List Cell := if a=0 then [] else [.mark]

def price (w : ℕ) : ℕ := 2*w+2

theorem scan (x : List Bool) (t : List Cell) (found : Bool) :
    Runs rule (.scan found) (store (bits x) [] t) (.rewind (found || x.any id))
      (store [] [] ((bits x).reverse ++ t)) (x.length+1) := by
  induction x generalizing t found with
  | nil => cases found <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons b x ih =>
    have one : Runs rule (.scan found) (store (bits (b :: x)) [] t) (.scan (found || b))
        (store (bits x) [] (.bit b :: t)) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [bits,List.reverse_cons,List.append_assoc,Bool.or_assoc,Nat.add_left_comm 1] using
      one.trans (ih (.bit b :: t) (found || b))

private theorem rewind (x t : List Cell) (found : Bool) :
    Runs rule (.rewind found) (store x [] t) .done
      (store (t.reverse ++ x) (if found then [.mark] else []) []) (t.length+1) := by
  induction t generalizing x with
  | nil => cases found <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c t ih =>
    have one : Runs rule (.rewind found) (store x [] (c :: t)) (.rewind found)
        (store (c :: x) [] t) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: x))

theorem runs (x : List Bool) :
    Runs rule (.scan false) (store (bits x) [] []) .done (store (bits x) (flag (BitXHeap.value x)) [])
      (price x.length) := by
  have a := scan x [] false
  have b := rewind [] (bits x).reverse (x.any id)
  simp only [Bool.false_or,List.append_nil,List.reverse_reverse,List.length_reverse,Verify.bits_length] at a b
  have flag_eq : (if x.any id then [.mark] else []) = flag (BitXHeap.value x) := by
    have h : (!x.any id) = true ↔ BitXHeap.value x=0 := BitXHeap.isZero_eq x
    cases e : x.any id <;> simp [flag,e] at h ⊢ <;> exact h
  rw [flag_eq] at b
  exact (a.trans b).mono (by unfold price; omega)

theorem runs_num {w a : ℕ} (fit : a<2^w) :
    Runs rule (.scan false) (store (num w a) [] []) .done (store (num w a) (flag a) []) (price w) := by
  simpa only [num,Mod.Update.low_eq,BitXHeap.value_encode fit,BitXHeap.encode_length] using runs (BitXHeap.encode w a)

end BitTape.Gcd.Mark
