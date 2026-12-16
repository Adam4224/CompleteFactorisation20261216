module

public import BitTapeMergeTransfer

@[expose] public section

/-! One comparison round. The smaller input advances. Equal keys
advance only the edge, emitting one complete contribution. -/
namespace BitTape.Merge
set_option autoImplicit false
set_option maxRecDepth 4096
variable {e x a b o y : List Cell}

variable {i j w : ℕ} {z : List Bool}

theorem restoreEdge_head (i w : ℕ) (e x a b o y : List Cell) :
    Runs rule .restoreEdge (bank e x ((head i w).reverse ++ a) b o y)
      .start (bank (head i w ++ e) x a b o y) (w+2) := by
  have h := backEdge_run (key i w ++ [Cell.sep]).reverse (by simp [key,bits]) e x a b o y
  rw [List.reverse_reverse, List.length_reverse,List.length_append,key_length] at h
  rw [head,List.reverse_cons,List.append_assoc]
  exact h

theorem restoreValue_head (i w : ℕ) (e x a b o y : List Cell) :
    Runs rule .restoreValue (bank e x a ((head i w).reverse ++ b) o y)
      .start (bank e (head i w ++ x) a b o y) (w+2) := by
  have h := backValue_run (key i w ++ [Cell.sep]).reverse (by simp [key,bits]) e x a b o y
  rw [List.reverse_reverse,List.length_reverse,List.length_append,key_length] at h
  rw [head,List.reverse_cons,List.append_assoc]
  exact h

@[simp] theorem low_length (d w : ℕ) : (low d w).length = w := digits_length d 0 w

def edge (w i d : ℕ) := ready w (i,low d w)

theorem lower_pass (hi : i<2^w) (hj : j<2^w) (lt : i<j)
    (d : ℕ) (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .start (bank (edge w i d ++ e) (ready w (j,z) ++ x) a b o y)
      .start (bank e (ready w (j,z) ++ x) ((edge w i d).reverse ++ a) b o y) (3*w+5) := by
  have c := compare_run hi hj (tailBits (low d w)++e) (tailBits z++x) a b o y
  rw [order,ite_eq_left lt] at c
  have s := skipEdge_run (low d w) e (tailBits z++x) ((head i w).reverse++a)
    ((head j w).reverse++b) o y
  have r := restoreValue_head j w e (tailBits z++x)
    ((tailBits (low d w)).reverse++((head i w).reverse++a)) b o y
  simp only [edge,ready_eq,List.reverse_append,List.append_assoc]
  exact ((c.trans s).trans r).mono (by rw [low_length]; omega)

theorem higher_pass (hi : i<2^w) (hj : j<2^w) (lt : j<i)
    (d : ℕ) (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .start (bank (edge w i d ++ e) (ready w (j,z) ++ x) a b o y)
      .start (bank (edge w i d ++ e) x a ((ready w (j,z)).reverse ++ b) o y)
      (2*w+z.length+5) := by
  have c := compare_run hi hj (tailBits (low d w)++e) (tailBits z++x) a b o y
  rw [order,ite_eq_right (Nat.not_lt_of_ge lt.le),ite_eq_left lt] at c
  have s := skipValue_run z (tailBits (low d w)++e) x ((head i w).reverse++a)
    ((head j w).reverse++b) o y
  have r := restoreEdge_head i w (tailBits (low d w)++e) x
    a ((tailBits z).reverse++((head j w).reverse++b)) o y
  simp only [edge,ready_eq,List.reverse_append,List.append_assoc]
  exact ((c.trans s).trans r).mono (by omega)

theorem same_pass (hi : i<2^w) (d : ℕ) (z : List Bool) (e x a b o y : List Cell) :
    Runs rule .start (bank (edge w i d ++ e) (ready w (i,z) ++ x) a b o y)
      .start (bank e (ready w (i,z) ++ x) ((edge w i d).reverse ++ a) b
        ((incoming w (d,z)).reverse ++ o) y)
      (3*w+2*z.length+8) := by
  let p := (head i w).reverse
  let u := (tailBits (low d w)).reverse++(p++a)
  let v := (bits (low d w)).reverse++o
  have c := compare_run hi hi (tailBits (low d w)++e) (tailBits z++x) a b o y
  rw [order,ite_eq_right (Nat.lt_irrefl _),ite_eq_right (Nat.lt_irrefl _)] at c
  have s := copyEdge_run (low d w) e (tailBits z++x) (p++a) (p++b) o y
  have sp : Runs rule .emitSep (bank e (tailBits z++x) u (p++b) (.mark::v) y)
      .copyValue (bank e (tailBits z++x) u (p++b) (.sep::.mark::v) y) 1 :=
    .one rfl (by intro k; cases k <;> rfl)
  have t := copyValue_run z e x u (p++b) (.sep::.mark::v) y
  have r := restoreValue_run i w z e x u b ((tailBits z).reverse++ .sep::.mark::v) y
  simp only [ready_eq,List.reverse_append,List.append_assoc] at r
  have output : incoming w (d,z) = bits (low d w) ++ .mark::.sep::tailBits z := rfl
  rw [output]
  simp only [edge,ready_eq,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append]
  exact ((((c.trans s).trans sp).trans t).trans r).mono (by rw [low_length]; omega)

end BitTape.Merge
#print axioms BitTape.Merge.same_pass
