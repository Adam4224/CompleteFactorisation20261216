module

public import BitTapeOrderExpandLines
public import BitTapeOrderExpandMatch

@[expose] public section

/-! Filter the serialized slot prefix before interpreting record
multiplicities. Earlier rows and repeated points retain their order. -/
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

open ScaleRun (maskRow)
open Pick (bodies)
open PrivateWordProduct (Records)

def key (j : FieldSlot k) := bits (number (slotID j))

theorem body_eq (A : Archive raw k) (i : A.Row) :
    body A i=number (slotID (A.origin i))++rows (A.record i) := rfl

theorem enter (u s o : L) (xs : List Bool) :
    Run .start (st u (maskRow xs++s) o) .compare (st u (bits xs++(.last::s)) o) 1 := by
  unfold maskRow
  rw [List.append_assoc,List.singleton_append]
  cases xs <;> exact Runs.one rfl (by intro i;cases i <;> rfl)

theorem width (xs : List Bool) : (maskRow xs).length=xs.length+1 := by
  simp [maskRow,bits]

theorem row (A : Archive raw k) (i : A.Row) (j : FieldSlot k) (B : ℕ)
    (fit : ∀ r∈A.record i,r.1.2≤B) (s o : L) :
    Run .start (st (key j) (maskRow (body A i)++s) o) .start
      (st (key j) s ((points (copies (A.fieldRecord j i))).reverse++o))
      (40*(B+1)*(maskRow (body A i)).length) := by
  have h := enter (key j) s o (body A i)
  rw [width,NativeMixedLedger.Archive.fieldRecord]
  by_cases e : A.origin i=j
  · rw [ite_eq_left e]
    rw [body_eq,e,words_append,List.append_assoc] at h
    have g := hit [] (bits (rows (A.record i))++(.last::s)) o (number (slotID j))
    have a := records (key j) s o (A.record i) B fit
    rw [body_eq,e,List.length_append]
    apply ((h.trans g).trans a).mono
    rw [List.length_nil]
    ring_nf;omega
  · rw [ite_eq_right e]
    have no : ∀ z, number (slotID j)++z≠body A i := by
      intro z eq
      rw [body_eq] at eq
      exact e (NativeMixedLedger.slotID_injective
        (Pick.Content.nat.unique (x:=slotID (A.origin i)) (y:=slotID j)
          (a:=rows (A.record i)) (b:=z) eq.symm).1)
    have g := miss [] s o _ _ no
    apply (h.trans g).mono
    rw [List.length_nil];ring_nf;omega

theorem copies_append (xs ys : Records) : copies (xs++ys)=copies xs++copies ys := by
  simp [copies]

def answer (A : Archive raw k) (ids : List A.Row) (j : FieldSlot k) :=
  points (copies (ids.flatMap (A.fieldRecord j)))

theorem scan (A : Archive raw k) (ids : List A.Row) (j : FieldSlot k) (B : ℕ)
    (fit : ∀ i∈ids,∀ r∈A.record i,r.1.2≤B) (o : L) :
    Run .start (st (key j) (bodies (body A) ids) o) .start
      (st (key j) [] ((answer A ids j).reverse++o))
      (40*(B+1)*(bodies (body A) ids).length) := by
  induction ids generalizing o with
  | nil =>
    rw [show (bodies (body A) []).length=0 by rfl,Nat.mul_zero]
    exact .refl _ _
  | cons i ids ih =>
    have h := row A i j B (fit _ List.mem_cons_self) (bodies (body A) ids) o
    have g := ih (fun x hx=>fit x (List.mem_cons_of_mem _ hx))
      ((points (copies (A.fieldRecord j i))).reverse++o)
    rw [show bodies (body A) (i::ids)=maskRow (body A i)++bodies (body A) ids by
          simp [bodies],List.length_append,Nat.mul_add]
    rw [answer,List.flatMap_cons,copies_append,points_append,List.reverse_append,List.append_assoc]
    exact h.trans g

theorem finish (k o d : L) :
    Run .reverse (st k [] o (d:=d)) .done (st k [] [] (d:=o.reverse++d)) (o.length+1) := by
  induction o generalizing d with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c o ih =>
    have h : Run .reverse (st k [] (c::o) (d:=d)) .reverse (st k [] o (d:=c::d)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

theorem run (A : Archive raw k) (ids : List A.Row) (j : FieldSlot k) (B : ℕ)
    (fit : ∀ i∈ids,∀ r∈A.record i,r.1.2≤B) :
    Run .start (st (key j) (bodies (body A) ids) []) .done
      (st (key j) [] [] (d:=answer A ids j))
      (2*(40*(B+1)*(bodies (body A) ids).length)+2) := by
  have h := scan A ids j B fit []
  rw [List.append_nil] at h
  have bound : (answer A ids j).reverse.length≤0+40*(B+1)*(bodies (body A) ids).length := h.length .rev
  have g : Run .start (st (key j) [] (answer A ids j).reverse)
      .reverse (st (key j) [] (answer A ids j).reverse) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have r := finish (key j) (answer A ids j).reverse []
  rw [List.reverse_reverse,List.append_nil] at r
  exact ((h.trans g).trans r).mono (by omega)

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.run
