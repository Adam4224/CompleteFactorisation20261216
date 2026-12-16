module

public import BitTapeOrderExpandCore

@[expose] public section

/-! Multiplicity replay is local to one pair. The reverse-output tape
only grows on the return pass, when the next original low digit is on
top. This preserves the order both within and between pairs. -/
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


def point (x : Atom) := record (x.point.1:ℤ) ++ record (x.point.2:ℤ)

theorem point_cons (x : Atom) (xs : List Atom) :
    points (x::xs)=point x++points xs := by simp [point]

theorem points_append (xs ys : List Atom) :
    points (xs++ys)=points xs++points ys := List.flatMap_append

theorem point_count (x : Atom) (n : ℕ) :
    (points (List.replicate n x)).length=n*(point x).length := by
  induction n with
  | zero => rw [Nat.zero_mul];rfl
  | succ n ih =>
    rw [List.replicate_succ,point_cons,List.length_append,ih,Nat.succ_mul,add_comm]

theorem copy (k s o t b : L) (n a : ℕ) :
    Run .copy (st k s o t n a b) .uncopy (st k s o [] n a (t.reverse++b))
      (t.length+1) := by
  induction t generalizing b with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    have h : Run .copy (st k s o (c::t) n a b) .copy (st k s o t n a (c::b)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _)).mono (by omega)

theorem uncopy (k s o t b : L) (n a : ℕ) :
    Run .uncopy (st k s o t n a b) .next (st k s (b.reverse++o) (b.reverse++t) n a)
      (b.length+1) := by
  induction b generalizing o t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c b ih =>
    have h : Run .uncopy (st k s o t n a (c::b)) .uncopy (st k s (c::o) (c::t) n a b) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih _ _)).mono (by omega)

theorem drop_pair (k s o t : L) (a : ℕ) :
    Run .drop (st k s o t 0 a) .reset (st k s o [] 0 a) (t.length+1) := by
  induction t with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c t ih =>
    have h : Run .drop (st k s o (c::t) 0 a) .drop (st k s o t 0 a) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    exact (h.trans ih).mono (by rw [List.length_cons];omega)

theorem reset (k s o : L) (n a : ℕ) :
    Run .reset (st k s o [] n a) (.factors false) (st k s o [] (n+a)) (a+1) := by
  induction a generalizing n with
  | zero => exact .one rfl (by intro i;cases i <;> rfl)
  | succ a ih =>
    have h : Run .reset (st k s o [] n (a+1)) .reset (st k s o [] (n+1) a) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    rw [show n+(a+1)=n+1+a by omega]
    exact (h.trans (ih _)).mono (by omega)

theorem replay (k s o : L) (x : Atom) (n a : ℕ) :
    Run .next (st k s o (point x).reverse n a) .drop
      (st k s ((points (List.replicate n x)).reverse++o) (point x).reverse 0 (n+a))
      (n*(2*(point x).length+3)+1) := by
  induction n generalizing a o with
  | zero =>
    rw [Nat.zero_add,Nat.zero_mul]
    exact .one rfl (by intro i;cases i <;> rfl)
  | succ n ih =>
    have h : Run .next (st k s o (point x).reverse (n+1) a)
        .copy (st k s o (point x).reverse n (a+1)) 1 :=
      .one rfl (by intro i;cases i <;> rfl)
    have g := copy k s o (point x).reverse [] n (a+1)
    rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
    have r := uncopy k s o [] (point x) n (a+1)
    rw [List.append_nil] at r
    rw [List.replicate_succ,point_cons,List.reverse_append,List.append_assoc,
      show n+1+a=n+(a+1) by omega,Nat.succ_mul]
    exact (((h.trans g).trans r).trans (ih _ _)).mono (by omega)

theorem emit (k s o : L) (x : Atom) (n : ℕ) :
    Run .next (st k s o (point x).reverse n) (.factors false)
      (st k s ((points (List.replicate n x)).reverse++o) [] n)
      (n*(2*(point x).length+3)+(point x).length+n+3) := by
  have h := replay k s o x n 0
  have g := drop_pair k s ((points (List.replicate n x)).reverse++o) (point x).reverse n
  have r := reset k s ((points (List.replicate n x)).reverse++o) 0 n
  rw [List.length_reverse] at g
  rw [Nat.zero_add] at r
  exact ((h.trans g).trans r).mono (by omega)

end BitTape.Order.Expand
#print axioms BitTape.Order.Expand.emit
