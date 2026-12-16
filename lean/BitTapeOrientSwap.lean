module

public import BitTapeOrientSwapRow
public import BitTapeMergeWalk

@[expose] public section

/-! Transpose all prepared edges, retain the original stream,
and transfer the new stream from its reverse buffer. -/
namespace BitTape.Orient
set_option autoImplicit false
set_option maxRecDepth 4096


def raw (w : ℕ) (es : List (ℕ×ℕ)) :=
  input w (es.map fun z=>(z.1,low z.2 w))

theorem raw_cons (w i j : ℕ) (es : List (ℕ×ℕ)) :
    raw w ((j,i)::es) = right w i j ++ raw w es := rfl

namespace Swap

theorem rewind_src (s a b : List Cell) :
    Runs rule .rewindSrc (bank s [] a b)
      .rewindDest (bank (a.reverse++s) [] [] b) (a.length+1) := by
  induction a generalizing s with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons u a ih =>
    have h := ih (u::s)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewind_dest (s d b : List Cell) :
    Runs rule .rewindDest (bank s d [] b)
      .done (bank s (b.reverse++d) [] []) (b.length+1) := by
  induction b generalizing d with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons u b ih =>
    have h := ih (u::d)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem walk (w : ℕ) (es : List (ℕ×ℕ)) (a b : List Cell) :
    Runs rule .start (bank (Merge.support w es) [] a b)
      .done (setup (a.reverse++Merge.support w es) (b.reverse++raw w (es.map Prod.swap)))
      (a.length+b.length+es.length*(7*w+11)+3) := by
  induction es generalizing a b with
  | nil =>
    have f : Runs rule .start (bank [] [] a b) .rewindSrc (bank [] [] a b) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    have u := rewind_src [] a b
    have v := rewind_dest (a.reverse++[]) [] b
    exact ((f.trans u).trans v).mono (by simp; omega)
  | cons e es ih =>
    obtain ⟨i,j⟩ := e
    have h := row_run w i j (Merge.support w es) a b
    have r := ih ((left w i j).reverse++a) ((right w i j).reverse++b)
    simp only [List.reverse_append,List.reverse_reverse,List.append_assoc] at r
    have src : Merge.support w ((i,j)::es) = left w i j ++ Merge.support w es := rfl
    rw [src,List.map_cons,Prod.swap_prod_mk,raw_cons,List.length_cons]
    exact (h.trans r).mono (by
      simp only [List.length_append,List.length_reverse,length_left,length_right,Nat.succ_mul es.length]
      omega)

theorem run (w : ℕ) (es : List (ℕ×ℕ)) :
    Runs rule .start (setup (Merge.support w es) [])
      .done (setup (Merge.support w es) (raw w (es.map Prod.swap)))
      (es.length*(7*w+11)+3) := by
  simpa only [List.length_nil,Nat.zero_add,List.reverse_nil,List.nil_append,setup] using walk w es [] []

end Swap
end BitTape.Orient
#print axioms BitTape.Orient.Swap.run
