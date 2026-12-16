module

public import BitTapeValidateProjectRow
public import BitTapeValidateMath

@[expose] public section

/-! The projected vector has its original keys and one payload bit
per record. Both the old input and the new output finish at their heads. -/
namespace BitTape.Validate.ProjectTape

def selected (j : ℕ) (xs : List Row) : List Row := xs.map (fun x => (x.1,[x.2[j]?.getD false]))

def price (w k m : ℕ) := m*(3*w+3*k+11)+k+4

private theorem record_at (w k j : ℕ) (x : Row) (tail a o y : List Cell)
    (width : x.2.length = k) (fit : j < k) :
    Runs rule .start (store (ready w x ++ tail) (position j) a [] o y)
      .start (store tail (position j) ((ready w x).reverse ++ a) []
        ((ready w (x.1,[x.2[j]?.getD false])).reverse ++ o) y) (w+k+j+4) := by
  have present : j < x.2.length := by omega
  let pre := x.2.take j
  let post := x.2.drop (j+1)
  let bit := x.2[j]'present
  have len : pre.length = j := by simp [pre,min_eq_left present.le]
  have rest : post.length+j+1 = k := by simp [post,width]; omega
  have split : pre ++ bit :: post = x.2 := by
    simp only [pre,post,bit,←List.drop_eq_getElem_cons present,List.take_append_drop]
  have get : bit = x.2[j]?.getD false := by simp [bit,List.getElem?_eq_getElem present]
  have h := record w x.1 pre bit post tail a o y
  rw [len,split,get] at h
  have key : (x.1,x.2) = x := Prod.eta _
  rw [key] at h
  exact h.mono (by omega)

private theorem scan (w k j : ℕ) (xs : List Row) (a o y : List Cell)
    (width : ∀ x ∈ xs, x.2.length = k) (fit : j < k) :
    Runs rule .start (store (output w xs) (position j) a [] o y)
      .start (store [] (position j) ((output w xs).reverse ++ a) []
        ((output w (selected j xs)).reverse ++ o) y) (xs.length*(w+k+j+4)) := by
  induction xs generalizing a o with
  | nil => simpa [output,block,selected] using
      (Runs.refl (P:=rule) .start (store [] (position j) a [] o y))
  | cons x xs ih =>
    have first := record_at w k j x (output w xs) a o y (width x List.mem_cons_self) fit
    have rest := ih ((ready w x).reverse ++ a) ((ready w (x.1,[x.2[j]?.getD false])).reverse ++ o)
      (fun u hu => width u (List.mem_cons_of_mem _ hu))
    simp only [selected,List.map_cons,Merge.out_cons,List.reverse_append,List.append_assoc]
    exact (first.trans rest).mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

private theorem erase_pos (p a o y : List Cell) :
    Runs rule .erasePos (store [] p a [] o y) .restoreSrc (store [] [] a [] o y) (p.length+1) := by
  induction p with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c p ih =>
    have one : Runs rule .erasePos (store [] (c :: p) a [] o y) .erasePos (store [] p a [] o y) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [Nat.add_left_comm 1] using one.trans ih

private theorem restore_src (x a o y : List Cell) :
    Runs rule .restoreSrc (store x [] a [] o y) .restoreOut
      (store (a.reverse ++ x) [] [] [] o y) (a.length+1) := by
  induction a generalizing x with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c a ih =>
    have one : Runs rule .restoreSrc (store x [] (c :: a) [] o y)
        .restoreSrc (store (c :: x) [] a [] o y) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: x))

private theorem restore_out (x o y : List Cell) :
    Runs rule .restoreOut (store x [] [] [] o y) .done
      (store x [] [] [] [] (o.reverse ++ y)) (o.length+1) := by
  induction o generalizing y with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c o ih =>
    have one : Runs rule .restoreOut (store x [] [] [] (c :: o) y)
        .restoreOut (store x [] [] [] o (c :: y)) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: y))

theorem runs (w k j : ℕ) (xs : List Row) (width : ∀ x ∈ xs, x.2.length = k) (fit : j < k) :
    Runs rule .start (setup (output w xs) (position j) []) .done
      (setup (output w xs) [] (output w (selected j xs))) (price w k xs.length) := by
  let a := (output w xs).reverse
  let o := (output w (selected j xs)).reverse
  have begin := scan w k j xs [] [] [] width fit
  simp only [List.append_nil] at begin
  have doneRows : Runs rule .start (store [] (position j) a [] o []) .erasePos (store [] (position j) a [] o []) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  have erased := erase_pos (position j) a o []
  have restored := restore_src [] a o []
  have result := restore_out (output w xs) o []
  simp only [a,o,List.append_nil,List.reverse_reverse,List.length_reverse] at restored result
  have inputLen : (output w xs).length = xs.length*(w+k+3) := by
    simpa only [output,Nat.zero_add] using Sparse.length_block w 0 xs width
  have encoded : ∀ x ∈ selected j xs, x.2.length = 1 := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    rfl
  have outLen : (output w (selected j xs)).length = xs.length*(w+4) := by
    simpa [output,selected,Nat.add_assoc] using Sparse.length_block w 0 (selected j xs) encoded
  rw [inputLen] at restored
  rw [outLen] at result
  have counted := (((begin.trans doneRows).trans erased).trans restored).trans result
  have extend : xs.length*(w+k+j+4) ≤ xs.length*(w+2*k+4) := Nat.mul_le_mul_left _ (by omega)
  have total : xs.length*(w+2*k+4)+xs.length*(w+k+3)+xs.length*(w+4) = xs.length*(3*w+3*k+11) := by
    rw [←Nat.mul_add,←Nat.mul_add]; congr 1; omega
  exact counted.mono (by simp [position,price]; omega)

theorem selected_field {m k : ℕ} (z : SparseSupportTranspose.Table m (SparseRecoveryCodec.Code k)) (j : Fin k) :
    selected j.val (fieldRows z) = fieldRows (unary (project z j)) := by
  rw [field_rows,field_rows]
  simp [selected,SparseSequentialProducts.coordinates,List.map_map,Function.comp_def,Sparse.encode,
    unary,project,List.ofFn_succ,j.isLt]

theorem runs_field {m k : ℕ} (w : ℕ) (z : SparseSupportTranspose.Table m (SparseRecoveryCodec.Code k)) (j : Fin k) :
    Runs rule .start (setup (Pass.vector w z) (position j.val) []) .done
      (setup (Pass.vector w z) [] (Pass.vector w (unary (project z j)))) (price w k m) := by
  have width : ∀ x ∈ fieldRows z, x.2.length = k := by
    rw [field_rows]
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Sparse.length_encode _
  have h := runs w k j.val (fieldRows z) width j.isLt
  rw [selected_field] at h
  simpa only [fieldRows,Sparse.length_payloads,BitSparseIndexed.keyed_length,Pass.vector] using h

end BitTape.Validate.ProjectTape
