module

public import BitTapeTransposeTransfer

@[expose] public section

/-! One transpose sweep emits the heads and moves the residual columns
in reverse order. A second sweep remounts them in their original order. -/
namespace BitTape.Transpose
open ScaleRun (masks maskRow masks_cons)

private theorem copy_tail (a tail s o : List Cell) (bs : List Bool) :
    Runs rule .copy (store a (maskRow bs ++ tail) s o) .take
      (store a tail ((maskRow bs).reverse ++ s) o) (bs.length+1) := by
  induction bs generalizing s with
  | nil => exact Control.copy_last
  | cons b bs ih =>
    have one := Control.copy_bit (a:=a) (cs:=maskRow bs ++ tail) (s:=s) (o:=o) (b:=b)
    have full := one.trans (ih (.bit b :: s))
    simpa [maskRow,bits,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using full

private theorem take_column (a tail s o : List Cell) (b : Bool) (bs : List Bool) :
    Runs rule .take (store a (maskRow (b :: bs) ++ tail) s o) .take
      (store a tail ((maskRow bs).reverse ++ s) (.bit b :: o)) (bs.length+2) := by
  have one := Control.take_bit (a:=a) (cs:=maskRow bs ++ tail) (s:=s) (o:=o) (b:=b)
  exact (one.trans (copy_tail a tail s (.bit b :: o) bs)).mono (by omega)

theorem scan_row (h : ℕ) (cs : Matrix) (a s o : List Cell) (fit : Wide (h+1) cs) :
    Runs rule .take (store a (masks cs) s o) .mount
      (store a [] ((masks (tails cs)).reverse ++ s) ((maskRow (front cs)).reverse ++ o))
      (cs.length*(h+2)+1) := by
  induction cs generalizing s o with
  | nil => simpa [masks,maskRow,bits,front,tails] using
      (Control.take_mark (a:=a) (cs:=[]) (s:=s) (o:=o))
  | cons c cs ih =>
    have size := fit c List.mem_cons_self
    have rest : Wide (h+1) cs := fun d ds => fit d (List.mem_cons_of_mem _ ds)
    cases c with
    | nil => simp at size
    | cons b bs =>
      have length : bs.length = h := by simpa using size
      have one := take_column a (masks cs) s o b bs
      rw [length] at one
      have later := ih ((maskRow bs).reverse ++ s) (.bit b :: o) rest
      have combined := one.trans later
      rw [masks_cons]
      have keyShape : maskRow (front ((b :: bs) :: cs)) = .bit b :: maskRow (front cs) := rfl
      have residual : masks (tails ((b :: bs) :: cs)) = maskRow bs ++ masks (tails cs) := masks_cons _ _
      rw [keyShape,residual]
      simp only [List.reverse_cons,List.reverse_append,List.append_assoc,List.singleton_append]
      exact combined.mono (by rw [List.length_cons,Nat.add_mul,one_mul]; omega)

theorem row (h : ℕ) (cs : Matrix) (a o : List Cell) (fit : Wide (h+1) cs) (nonempty : cs ≠ []) :
    Runs rule .pick (store a (masks cs) [] o) .pick
      (store a (masks (tails cs)) [] ((maskRow (front cs)).reverse ++ o))
      (cs.length*(2*h+3)+4) := by
  have ready : Runs rule .pick (store a (masks cs) [] o) .take (store a (masks cs) [] o) 1 := by
    cases cs with
    | nil => exact False.elim (nonempty rfl)
    | cons c cs =>
      have size := fit c List.mem_cons_self
      cases c with
      | nil => simp at size
      | cons b bs =>
        rw [masks_cons]
        exact Control.pick_bit
  have run := scan_row h cs a [] o fit
  simp only [List.append_nil] at run
  have reload := mount a [] (masks (tails cs)).reverse ((maskRow (front cs)).reverse ++ o)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,mask_length h _ (tail_width fit),tails_length] at reload
  have sum : cs.length*(h+2)+cs.length*(h+1) = cs.length*(2*h+3) := by
    rw [←Nat.mul_add]; congr 1; omega
  exact ((ready.trans run).trans reload).mono (by omega)

end BitTape.Transpose
