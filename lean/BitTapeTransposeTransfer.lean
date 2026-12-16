module

public import BitTapeTransposeMoves
public import BitTapeTransposeShape

@[expose] public section

/-! Mount one delimited matrix from the source stream and clear its
empty columns after the last row. Rebuild the output stream at the end. -/
namespace BitTape.Transpose
open ScaleRun (masks maskRow masks_cons)

theorem mount (a cs s o : List Cell) : Runs rule .mount (store a cs s o) .pick
    (store a (s.reverse ++ cs) [] o) (s.length+1) := by
  induction s generalizing cs with
  | nil => exact Control.mount_empty
  | cons c s ih =>
    have one := Control.mount_cell (a:=a) (cs:=cs) (s:=s) (o:=o) (c:=c)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: cs))

private theorem detach (a cs s o body : List Cell) (valid : Cell.mark ∉ body) :
    Runs rule .detach (store (body ++ .mark :: a) cs s o) .mount
      (store a cs (.mark :: (body.reverse ++ s)) o) (body.length+1) := by
  induction body generalizing s with
  | nil => exact Control.detach_mark
  | cons c body ih =>
    have good : c ≠ .mark := fun eq => valid (eq ▸ List.mem_cons_self)
    have rest : Cell.mark ∉ body := fun mem => valid (List.mem_cons_of_mem _ mem)
    have one := Control.detach_cell (a:=body ++ .mark :: a) (cs:=cs) (s:=s) (o:=o) good
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: s) rest)

theorem load_block (cs : Matrix) (a o : List Cell) :
    Runs rule .start (store (masks cs ++ a) [] [] o) .pick (store a (masks cs) [] o)
      (2*(masks cs).length+2) := by
  let body := cs.flatMap maskRow
  have valid : Cell.mark ∉ body := by
    intro mem
    obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp mem
    simp [maskRow,bits] at hc
  have enter : Runs rule .start (store (masks cs ++ a) [] [] o)
      .detach (store (masks cs ++ a) [] [] o) 1 := by
    change Runs rule .start (store ((body ++ [.mark]) ++ a) [] [] o)
      .detach (store ((body ++ [.mark]) ++ a) [] [] o) 1
    cases body <;> exact Control.start
  have split := detach a [] [] o body valid
  have shape : body ++ .mark :: a = masks cs ++ a := by simp [body,masks,List.append_assoc]
  have rev : Cell.mark :: (body.reverse ++ []) = (masks cs).reverse := by simp [body,masks]
  rw [shape,rev] at split
  have ready := mount a [] (masks cs).reverse o
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at ready
  have size : (masks cs).length = body.length+1 := by simp [masks,body]
  exact ((enter.trans split).trans ready).mono (by omega)

private theorem clear_block (cs : Matrix) (a o : List Cell) (fit : Wide 0 cs) :
    Runs rule .clear (store a (masks cs) [] o) .start
      (store a [] [] (.mark :: o)) (cs.length+1) := by
  induction cs with
  | nil => exact Control.clear_mark
  | cons c cs ih =>
    have empty := List.length_eq_zero_iff.mp (fit c List.mem_cons_self)
    subst c
    rw [masks_cons]
    have one := Control.clear_last (a:=a) (cs:=masks cs) (s:=[]) (o:=o)
    simpa [maskRow,bits,Nat.add_left_comm 1] using
      one.trans (ih (fun d hd => fit d (List.mem_cons_of_mem _ hd)))

theorem finish_block (cs : Matrix) (a o : List Cell) (fit : Wide 0 cs) :
    Runs rule .pick (store a (masks cs) [] o) .start
      (store a [] [] (.mark :: o)) (cs.length+2) := by
  have start : Runs rule .pick (store a (masks cs) [] o) .clear (store a (masks cs) [] o) 1 := by
    cases cs with
    | nil => exact Control.pick_mark
    | cons c cs =>
      have empty := List.length_eq_zero_iff.mp (fit c List.mem_cons_self)
      subst c
      rw [masks_cons]
      exact Control.pick_last
  exact (start.trans (clear_block cs a o fit)).mono (by omega)

theorem emit (a o : List Cell) : Runs rule .emit (store a [] [] o) .done
    (store (o.reverse ++ a) [] [] []) (o.length+1) := by
  induction o generalizing a with
  | nil => exact Control.emit_empty
  | cons c o ih =>
    have one := Control.emit_cell (a:=a) (cs:=[]) (s:=[]) (o:=o) (c:=c)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: a))

end BitTape.Transpose
