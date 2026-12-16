module

public import BitTapeScaleRunDot

@[expose] public section

/-! A row copies its header, runs its complete mask block, then
moves the source payload into history. -/
namespace BitTape.ScaleRun
set_option autoImplicit false
set_option maxRecDepth 4096

open ScaleMath (applyMasks)
variable {z : List Bool}

theorem header_run (t : List Bool) (x r a b o y : List Cell) :
    Runs rule .header (bank (bits t ++ .sep::x) r a b o y)
      .select (bank x r (.sep :: ((bits t).reverse ++ a)) b (.sep :: ((bits t).reverse ++ o)) y)
      (t.length+1) := by
  induction t generalizing a o with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d t ih =>
    have h := ih (.bit d::a) (.bit d::o)
    simp only [bits,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

def badge (i w : ℕ) := Cell.mark :: bits (high i w)

theorem ready_eq (i w : ℕ) (z : List Bool) :
    ready w (i,z) = badge i w ++ .sep :: maskRow z := rfl

theorem badge_run (i w : ℕ) (z : List Bool) (x r a b o y : List Cell) :
    Runs rule .start (bank (ready w (i,z) ++ x) r a b o y)
      .select (bank (maskRow z ++ x) r (.sep :: ((badge i w).reverse ++ a))
        b (.sep :: ((badge i w).reverse ++ o)) y)
      (w+2) := by
  have h := header_run (high i w) (maskRow z++x) r (.mark::a) b (.mark::o) y
  simp only [ready_eq,badge,List.cons_append,List.reverse_cons,List.append_assoc]
  exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono
    (by simp only [high,low,List.length_reverse,digits_length]; omega)

theorem finish_run (z : List Bool) (x r a b o y : List Cell) :
    Runs rule .finish (bank (maskRow z ++ x) r a b o y)
      .start (bank x r ((maskRow z).reverse ++ a) b (.last::o) y) (z.length+1) := by
  induction z generalizing a with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::a)
    simp only [mask_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem row_run (i w : ℕ) (ms : Block) (width : ∀ m∈ms, m.length=z.length)
    (x r a b o y : List Cell) :
    Runs rule .start (bank (ready w (i,z) ++ x) (masks ms ++ r) a b o y)
      .start (bank x r ((ready w (i,z)).reverse ++ a) ((masks ms).reverse ++ b)
        ((ready w (i,applyMasks ms z)).reverse ++ o) y)
      (w + ms.length*(2*z.length+3) + z.length+4) := by
  let u := (badge i w).reverse ++ a
  let v := (badge i w).reverse ++ o
  have f := badge_run i w z x (masks ms++r) a b o y
  have h := block_run ms width x r u b (.sep::v) y
  have j := finish_run z x r (.sep::u) ((masks ms).reverse++b)
    ((bits (applyMasks ms z)).reverse++ .sep::v) y
  have done := (f.trans h).trans j
  suffices hyp :
      (maskRow z).reverse ++ .sep :: u = (ready w (i,z)).reverse ++ a ∧
      .last :: ((bits (applyMasks ms z)).reverse ++ .sep :: v) =
        (ready w (i,applyMasks ms z)).reverse ++ o by
    rw [hyp.1,hyp.2] at done
    exact done.mono (by omega)
  simp [ready_eq,maskRow,u,v,List.reverse_append]

end BitTape.ScaleRun
#print axioms BitTape.ScaleRun.row_run
