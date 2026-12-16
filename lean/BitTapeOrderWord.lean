module

public import BitTapeOrderCoeff
public import BitTapeMove
public import BitTapeSweep

@[expose] public section

/-! Low-degree-first ordered words. Each coefficient has a sign, low-first
magnitude and an end cell. No length header is needed to splice a tail. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)

abbrev L := List Cell

def record (x : ℤ) := term x ++ [Cell.last]
def word (xs : Word) := xs.flatMap record

@[simp] theorem word_nil : word [] = [] := rfl
@[simp] theorem word_cons (x : ℤ) (xs : Word) : word (x::xs) = record x ++ word xs := rfl
@[simp] theorem word_append (p q : Word) : word (p++q) = word p ++ word q :=
  List.flatMap_append
@[simp] theorem record_length (x : ℤ) : (record x).length = width x + 1 := by
  simp [record,width]
theorem word_ne (x : ℤ) (p : Word) : word (x::p) ≠ [] := by
  simp [record,term,Rect.Signed.tape]

def digits (x : ℤ) := Rect.Signed.sign x :: BitXHeap.encode x.natAbs.size x.natAbs
theorem term_eq (x : ℤ) : term x = bits (digits x) := rfl

namespace Shift
inductive Stack where
  | src | dst | saved | tmp
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.src,.dst,.saved,.tmp}
  complete i := by cases i <;> simp

def bank (a b s t : L) : Store Stack Cell
  | .src => a
  | .dst => b
  | .saved => s
  | .tmp => t

inductive PC where
  | read (save : Bool) | back
  | turn (close : Bool)
  | grab | collect
  | done
  deriving DecidableEq, Fintype

def cmd (a b s t : Cmd Cell) : Stack → Cmd Cell
  | .src => a
  | .dst => b
  | .saved => s
  | .tmp => t

def rule : Rule Stack Cell PC
  | .read s, v => match v .src with
    | some (.bit b) => (.read s,cmd .pop .stay (if s then .push (.bit b) else .stay) (.push (.bit b)))
    | _ => (.back,cmd .pop .stay (if s then .push .last else .stay) .stay)
  | .back, v => match v .tmp with
    | some c => (.back, cmd .stay (.push c) .stay .pop)
    | none => (.done,fun _ => .stay)
  | .turn d, v => match v .src with
    | some c => (.turn d, cmd .pop (.push c) .stay .stay)
    | none => (.done,cmd .stay (if d then .push .last else .stay) .stay .stay)
  | .grab, _ => (.collect,cmd .pop .stay .stay .stay)
  | .collect, v => match v .src with
    | some (.bit b) => (.collect,cmd .pop (.push (.bit b)) .stay .stay)
    | _ => (.done,fun _ => .stay)
  | .done, _ => (.done,fun _ => .stay)

theorem stopped : Stopped rule .done := fun _ => rfl

def link : Link Stack Port where
  toSlot
    | .src => some .x
    | .dst => some .y
    | .saved => some .out
    | .tmp => none
  fromSlot
    | .x => some .src
    | .y => some .dst
    | .out => some .saved
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def action (pc : PC) := link.call rule pc .done stopped

theorem act {pc : PC} {a b s a' b' s' : L} {n : ℕ}
    (h : Runs rule pc (bank a b s []) .done (bank a' b' s' []) n) :
    (action pc).Exec (Add.bank a b s) (Add.bank a' b' s') n := by
  apply link.invoke stopped h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i h; cases i <;> cases h

theorem turn_run (d : Bool) (a b s : L) :
    Runs rule (.turn d) (bank a b s []) .done
      (bank [] (if d then .last :: (a.reverse++b) else a.reverse++b) s []) (a.length+1) := by
  induction a generalizing b with
  | nil => cases d <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x xs ih =>
    have step : Runs rule (.turn d) (bank (x::xs) b s []) (.turn d)
        (bank xs (x::b) s []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _)).mono (by omega)

theorem back (a b s t : L) : Runs rule .back (bank a b s t) .done
    (bank a (t.reverse++b) s []) (t.length+1) := by
  induction t generalizing b with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x xs ih =>
    have step : Runs rule .back (bank a b s (x::xs)) .back
        (bank a (x::b) s xs) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (step.trans (ih _)).mono (by omega)

def saving (d : Bool) (l s : L) := if d then l.reverse++s else s

theorem read (d : Bool) (xs : List Bool) (a s t : L) :
    Runs rule (.read d) (bank (bits xs ++ .last :: a) [] s t) .back
      (bank a [] (saving d (bits xs ++ [.last]) s) ((bits xs).reverse++t)) (xs.length+1) := by
  induction xs generalizing s t with
  | nil => cases d <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x xs ih =>
    have step : Runs rule (.read d) (bank (bits (x::xs) ++ .last :: a) [] s t) (.read d)
        (bank (bits xs ++ .last :: a) [] (if d then .bit x :: s else s) (.bit x :: t)) 1 := by
      cases d <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
    have r := step.trans (ih _ _)
    cases d <;> simp [saving,bits] at r ⊢ <;> exact r.mono (by omega)

theorem read_exec (d : Bool) (x : ℤ) (a s : L) :
    (action (.read d)).Exec (Add.bank (record x++a) [] s)
      (Add.bank a (term x) (saving d (record x) s)) (2*width x+2) := by
  have h := read d (digits x) a s []
  have h' := h.trans (back _ _ _ _)
  have e : (digits x).length = width x := by simp [digits,width]
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,bits,List.length_map,e] at h'
  apply act
  simp only [record,term_eq,List.append_assoc,List.singleton_append]
  exact h'.mono (by omega)

theorem turn_exec (a b s : L) : (action (.turn false)).Exec (Add.bank a b s)
    (Add.bank [] (a.reverse++b) s) (a.length+1) := act (turn_run false a b s)

theorem close_exec (x : ℤ) (b s : L) : (action (.turn true)).Exec (Add.bank (term x) b s)
    (Add.bank [] ((record x).reverse++b) s) (width x+1) := by
  have h := act (turn_run true (term x) b s)
  simpa [record,width] using h

theorem collect (bs : List Bool) (a b : L) (h : a = [] ∨ ∃ t, a = .last :: t) :
    Runs rule .collect (bank (bits bs ++ a) b [] []) .done
      (bank a ((bits bs).reverse++b) [] []) (bs.length + 1) := by
  induction bs generalizing b with
  | nil =>
    rcases h with rfl|⟨t,rfl⟩ <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x xs ih =>
    have step : Runs rule .collect (bank (bits (x::xs) ++ a) b [] []) .collect
        (bank (bits xs ++ a) (.bit x::b) [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    have r := step.trans (ih _)
    simp [bits] at r ⊢
    exact r.mono (by omega)

theorem grab_exec (x : ℤ) (p : Word) :
    (action .grab).Exec (Add.bank ((record x).reverse++(word p).reverse) [] [])
      (Add.bank (word p).reverse (term x) []) (width x+2) := by
  have h : (word p).reverse = [] ∨ ∃ t, (word p).reverse = .last :: t := by
    induction p with
    | nil => exact .inl rfl
    | cons a p ih =>
      right
      rcases ih with e|⟨t,e⟩ <;> simp [e,record]
  have t := collect (digits x).reverse (word p).reverse [] h
  have s : Runs rule .grab (bank ((record x).reverse++(word p).reverse) [] [] []) .collect
      (bank (bits (digits x).reverse ++ (word p).reverse) [] [] []) 1 := by
    simp [record,term_eq,bits]
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  have e : (digits x).length = width x := by simp [digits,width]
  have r := s.trans t
  simp [bits,e] at r
  apply act
  exact r.mono (by omega)

end Shift
end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.Shift.read_exec
