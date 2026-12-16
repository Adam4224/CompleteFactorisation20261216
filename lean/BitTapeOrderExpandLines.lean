module

public import BitTapeOrderExpandPair

@[expose] public section

/-! A record stores a binary multiplicity followed by a variable list
of points. The unary count is restored between points and swept on the
end tag, even for an empty record. -/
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

open BitFlagEntries (RowWord)
open PrivateWordProduct (Records)

def repeated (n : ℕ) (xs : List Atom) := (xs.map fun x => List.replicate n x).flatten
def content (xs : List Atom) := (many atoms).put (xs.map coordinates)

theorem content_cons (x : Atom) (xs : List Atom) :
    content (x::xs)=true::(payload x++content xs) := rfl
theorem repeated_cons (x : Atom) (xs : List Atom) (n : ℕ) :
    repeated n (x::xs)=List.replicate n x++repeated n xs := rfl

theorem clear (k s o : L) (n : ℕ) :
    Run .clear (st k s o [] n) .line (st k s o) (n+1) := by
  induction n with
  | zero => exact .one rfl (by intro i;cases i <;> rfl)
  | succ n ih =>
    have h : Run .clear (st k s o [] (n+1)) .clear (st k s o [] n) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (h.trans ih).mono (by omega)

theorem entries (k s o : L) (xs : List Atom) (n : ℕ) :
    Run .atom (st k (bits (content xs)++s) o [] n) .line
      (st k s ((points (repeated n xs)).reverse++o))
      (12*(n+1)*(content xs).length) := by
  induction xs generalizing o with
  | nil =>
    have h : Run .atom (st k (.bit false::s) o [] n) .clear (st k s o [] n) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have e : (content []).length=1 := rfl
    rw [e]
    exact (h.trans (clear _ _ _ _)).mono (by omega)
  | cons x xs ih =>
    have h := atom k (bits (content xs)++s) o x n
    have g := ih (expanded x n++o)
    rw [content_cons,show ∀ a, bits (true::a)=.bit true::bits a from fun _=>rfl,
      words_append,List.cons_append,List.append_assoc,List.length_cons,List.length_append,
      repeated_cons,points_append,List.reverse_append,List.append_assoc]
    exact (h.trans g).mono (by ring_nf;omega)

def lineCode (t : RowWord) := line.put (summary t)
def rows (rs : Records) := (many line).put (rs.map summary)
def single (r : RowWord) := repeated r.1.2 r.2

theorem line_eq (r : RowWord) : lineCode r=number r.1.2++content r.2 := rfl
theorem rows_eq (r : RowWord) (rs : Records) :
    rows (r::rs)=true::(lineCode r++rows rs) := rfl
theorem copies_eq (r : RowWord) (rs : Records) : copies (r::rs)=single r++copies rs := rfl

theorem entry (k s o : L) (r : RowWord) (B : ℕ) (fit : r.1.2≤B) :
    Run .line (st k (.bit true::(bits (lineCode r)++s)) o) .line
      (st k s ((points (single r)).reverse++o)) (30*(B+1)*((lineCode r).length+1)) := by
  let t := bits (content r.2)++s
  let a := bits (number r.1.2)++t
  have h : Run .line (st k (.bit true::a) o) (.tag .mult) (st k a o) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have g := multiplicity k t o r.1.2
  have d := entries k s o r.2 r.1.2
  rw [line_eq,words_append,List.append_assoc,List.length_append]
  apply ((h.trans g).trans d).mono
  have e := Nat.mul_le_mul_right (content r.2).length fit
  rw [number_length]
  ring_nf at e ⊢
  omega

theorem records (k s o : L) (rs : Records) (B : ℕ) (fit : ∀ r∈rs,r.1.2≤B) :
    Run .line (st k (bits (rows rs)++(.last::s)) o)
      .start (st k s ((points (copies rs)).reverse++o)) (30*(B+1)*(rows rs).length) := by
  induction rs generalizing o with
  | nil =>
    have h : Run .line (st k (.bit false::.last::s) o) .tail (st k (.last::s) o) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g : Run .tail (st k (.last::s) o) .start (st k s o) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [show (rows []).length=1 by rfl]
    exact (h.trans g).mono (by omega)
  | cons r rs ih =>
    have h := entry k (bits (rows rs)++(.last::s)) o r B (fit _ List.mem_cons_self)
    have g := ih ((points (single r)).reverse++o) (fun t e => fit t (List.mem_cons_of_mem _ e))
    rw [rows_eq,show ∀ a, bits (true::a)=.bit true::bits a from fun _=>rfl,
      words_append,List.cons_append,List.append_assoc,List.length_cons,List.length_append,
      copies_eq,points_append,List.reverse_append,List.append_assoc]
    exact (h.trans g).mono (by ring_nf;omega)

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.records
