module

public import BitTapeMergeCompare

@[expose] public section

/-! Sequential movement through a single record. Every marker,
separator and end symbol receives its own tick. -/
namespace BitTape.Merge
set_option autoImplicit false
set_option maxRecDepth 4096
variable {e x a b o y : List Cell}


def tailBits (z : List Bool) := bits z ++ [Cell.last]
def body (i w : ℕ) (z : List Bool) := key i w ++ .sep :: tailBits z

theorem tail_cons (d : Bool) (z : List Bool) :
    tailBits (d::z) = .bit d :: tailBits z := rfl

theorem body_length (i w : ℕ) (z : List Bool) : (body i w z).length = w+z.length+2 := by
  simp [body,tailBits,bits]
  omega

theorem ready_body (i w : ℕ) (z : List Bool) : ready w (i,z) = .mark::body i w z := rfl

theorem ready_eq (i w : ℕ) (z : List Bool) : ready w (i,z) = head i w ++ tailBits z := by
  simp [ready_body,body,head]

theorem skipEdge_run (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .skipEdge (bank (tailBits z ++ e) x a b o y)
      .restoreValue (bank e x ((tailBits z).reverse ++ a) b o y) (z.length+1) := by
  induction z generalizing a with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::a)
    rw [tail_cons]
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem copyEdge_run (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .copyEdge (bank (tailBits z ++ e) x a b o y)
      .emitSep (bank e x ((tailBits z).reverse ++ a) b (.mark :: ((bits z).reverse ++ o)) y)
      (z.length+1) := by
  induction z generalizing a o with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::a) (.bit d::o)
    rw [tail_cons]
    simp only [bits,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem backEdge_run (s : List Cell) (clear : .mark ∉ s) (e x a b o y : List Cell) :
    Runs rule .restoreEdge (bank e x (s ++ .mark::a) b o y)
      .start (bank (.mark :: (s.reverse ++ e)) x a b o y) (s.length+1) := by
  induction s generalizing e with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d s ih =>
    have nd : d ≠ .mark := fun eq=>clear (eq ▸ List.mem_cons_self)
    have h := ih (fun h'=>clear (List.mem_cons_of_mem _ h')) (d::e)
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one (by cases d <;> first | rfl | contradiction)
      (by intro c; cases d <;> cases c <;> rfl)).trans h).mono (by omega)

theorem restoreEdge_run (i w : ℕ) (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .restoreEdge (bank e x ((ready w (i,z)).reverse ++ a) b o y)
      .start (bank (ready w (i,z) ++ e) x a b o y) (w+z.length+3) := by
  have h := backEdge_run (body i w z).reverse (by simp [body,key,bits,tailBits]) e x a b o y
  rw [List.reverse_reverse, List.length_reverse,body_length] at h
  rw [ready_body,List.reverse_cons,List.append_assoc]
  exact h

theorem skipValue_run (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .skipValue (bank e (tailBits z ++ x) a b o y)
      .restoreEdge (bank e x a ((tailBits z).reverse ++ b) o y) (z.length+1) := by
  induction z generalizing b with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::b)
    rw [tail_cons]
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem copyValue_run (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .copyValue (bank e (tailBits z ++ x) a b o y)
      .restoreValue (bank e x a ((tailBits z).reverse ++ b) ((tailBits z).reverse ++ o) y)
      (z.length+1) := by
  induction z generalizing b o with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::b) (.bit d::o)
    rw [tail_cons]
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem backValue_run (s : List Cell) (clear : .mark ∉ s) (e x a b o y : List Cell) :
    Runs rule .restoreValue (bank e x a (s ++ .mark::b) o y)
      .start (bank e (.mark :: (s.reverse ++ x)) a b o y) (s.length+1) := by
  induction s generalizing x with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d s ih =>
    have nd : d ≠ .mark := fun eq=>clear (eq ▸ List.mem_cons_self)
    have h := ih (fun h'=>clear (List.mem_cons_of_mem _ h')) (d::x)
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one (by cases d <;> first | rfl | contradiction)
      (by intro c; cases d <;> cases c <;> rfl)).trans h).mono (by omega)

theorem restoreValue_run (i w : ℕ) (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .restoreValue (bank e x a ((ready w (i,z)).reverse ++ b) o y)
      .start (bank e (ready w (i,z) ++ x) a b o y) (w+z.length+3) := by
  have h := backValue_run (body i w z).reverse (by simp [body,key,bits,tailBits]) e x a b o y
  rw [List.reverse_reverse, List.length_reverse,body_length] at h
  rw [ready_body,List.reverse_cons,List.append_assoc]
  exact h

end BitTape.Merge
#print axioms BitTape.Merge.restoreValue_run
