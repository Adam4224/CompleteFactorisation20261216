module

public import BitTapeOrderExpandRead

@[expose] public section

/-! Select a row by testing its first prefix code. Only matched cells of
the slot key move, even if the slot code is much longer than a row.
Any mismatch skips to the row delimiter without parsing the tail. -/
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


def saved (a key s o : L) := st key s o [] 0 0 [] a

theorem back (ok : Bool) (a key s o : L) :
    Run (.back ok) (saved a key s o) (if ok then .line else .skip)
      (st (a.reverse++key) s o) (a.length+1) := by
  induction a generalizing key with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c a ih =>
    have h : Run (.back ok) (saved (c::a) key s o)
        (.back ok) (saved a (c::key) s o) 1 := .one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

theorem skip (key s o : L) (xs : List Bool) :
    Run .skip (st key (bits xs++(.last::s)) o) .start
      (st key s o) (xs.length+1) := by
  induction xs with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons x xs ih =>
    have h : Run .skip (st key (bits (x::xs)++(.last::s)) o)
        .skip (st key (bits xs++(.last::s)) o) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (h.trans ih).mono (by rw [List.length_cons];omega)

theorem align (x : Bool) (a key s o : L) :
    Run .compare (saved a (.bit x::key) (.bit x::s) o)
      .compare (saved (.bit x::a) key s o) 1 := by
  cases x <;> exact Runs.one rfl (by intro i;cases i <;> rfl)

theorem hit (a s o : L) (xs : List Bool) :
    Run .compare (saved a (bits xs) (bits xs++s) o)
      .line (st (a.reverse++bits xs) s o) (2*xs.length+a.length+2) := by
  induction xs generalizing a with
  | nil =>
    have h : Run .compare (saved a [] s o) (.back true) (saved a [] s o) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (h.trans (back true a [] s o)).mono (by rw [List.length_nil];omega)
  | cons x xs ih =>
    have h := align x a (bits xs) (bits xs++s) o
    have g := ih (.bit x::a)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at g
    exact (h.trans g).mono (by rw [List.length_cons];omega)

theorem miss_finish (a key s o : L) (ys : List Bool) :
    Run (.back false) (saved a key (bits ys++(.last::s)) o)
      .start (st (a.reverse++key) s o) (a.length+1+(ys.length+1)) :=
  (back false _ _ _ _).trans (skip _ _ _ _)

theorem miss (a s o : L) (xs ys : List Bool) (ne : ∀ z,xs++z≠ys) :
    Run .compare (saved a (bits xs) (bits ys++(.last::s)) o)
      .start (st (a.reverse++bits xs) s o) (3*ys.length+a.length+3) := by
  induction xs generalizing a ys with
  | nil => exact absurd rfl (ne ys)
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h : Run .compare (saved a (bits (x::xs)) (.last::s) o)
          (.back false) (saved a (bits (x::xs)) (.last::s) o) 1 :=
        .one rfl (by intro i;cases i <;> rfl)
      exact (h.trans (miss_finish a _ s o [])).mono (by rw [List.length_nil];omega)
    | cons y ys =>
      by_cases eq : x=y
      · subst y
        have h := align x a (bits xs) (bits ys++(.last::s)) o
        have g := ih (.bit x::a) ys (fun z e => ne z (congrArg (List.cons x) e))
        rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at g
        exact (h.trans g).mono (by rw [List.length_cons];omega)
      · let t := saved a (bits (x::xs)) (bits (y::ys)++(.last::s)) o
        have h : Run .compare t (.back false) t 1 := by
          unfold t
          cases x <;> cases y <;> first | contradiction | exact Runs.one rfl (by intro i;cases i <;> rfl)
        exact (h.trans (miss_finish a _ s o (y::ys))).mono (by rw [List.length_cons];omega)

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.miss
