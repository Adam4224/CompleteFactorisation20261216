module

public import BitTapeReplayDot
public import BitTapeScaleRunWalk

@[expose] public section

/-! A full coordinate update leaves the coefficient block at the
same position, without copying it elsewhere in the stream. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024
namespace Add
open ScaleRun (Block masks maskRow mask_cons mask_length masks_cons)
open ScaleMath (dot applyMasks)
variable {u m v : List Bool} {ms : Block}

open ScaleRun (badge ready_eq)

theorem header_run (t : List Bool) (x z r a o : L) :
    Runs rule .header (bank (bits t ++ .sep::x) (bits t ++ .sep::z) r a [] o)
      .select (bank x z r (.sep :: ((bits t).reverse ++ a)) [] (.sep :: ((bits t).reverse ++ o)))
      (t.length+1) := by
  induction t generalizing a o with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d t ih =>
    have h := ih (.bit d::a) (.bit d::o)
    simp only [bits,List.map_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem badge_run (i w : ℕ) (u v : List Bool) (x z r a o : L) :
    Runs rule .start (bank (ready w (i,u) ++ x) (ready w (i,v) ++ z) r a [] o)
      .select (bank (maskRow u ++ x) (maskRow v ++ z) r (.sep :: ((badge i w).reverse ++ a))
        [] (.sep :: ((badge i w).reverse ++ o)))
      (w+2) := by
  have h := header_run (high i w) (maskRow u++x) (maskRow v++z) r (.mark::a) (.mark::o)
  simp only [ready_eq,badge,List.cons_append,List.reverse_cons,List.append_assoc]
  exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono
    (by simp only [high,low,List.length_reverse,digits_length]; omega)

theorem restore_masks (x z r a b o : L) :
    Runs rule .rewindMask (bank x z r a b o)
      .finish (bank x z (b.reverse++r) a [] o) (b.length+1) := by
  induction b generalizing r with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d b ih =>
    have h := ih (d::r)
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem finish_run (u : List Bool) (x z r a o : L) :
    Runs rule .finish (bank (maskRow u ++ x) (.last::z) r a [] o)
      .start (bank x z r ((maskRow u).reverse ++ a) [] (.last::o)) (u.length+1) := by
  induction u generalizing a with
  | nil => exact .one rfl (by intro c; cases c <;> rfl)
  | cons d u ih =>
    have h := ih (.bit d::a)
    simp only [mask_cons,List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro c; cases c <;> rfl)).trans h).mono (by omega)

theorem row_run (i w : ℕ) (size : ms.length=v.length) (width : ∀ m∈ms, m.length=u.length)
    (x z r a o : L) :
    Runs rule .start (bank (ready w (i,u) ++ x) (ready w (i,v) ++ z) (masks ms++r) a [] o)
      .start (bank x z (masks ms++r) ((ready w (i,u)).reverse ++ a) []
        ((ready w (i,updateBits ms u v)).reverse ++ o))
      (w + ms.length*(2*u.length+3) + (masks ms).length + u.length + 5) := by
  let a' := (badge i w).reverse ++ a
  let o' := (badge i w).reverse ++ o
  let buf := (bits (updateBits ms u v)).reverse++ .sep::o'
  have f := badge_run i w u v x z (masks ms++r) a o
  have h := block_run size width x z r a' [] (.sep::o')
  rw [List.append_nil] at h
  have j := restore_masks (maskRow u++x) (.last::z) r (.sep::a') (masks ms).reverse buf
  rw [List.reverse_reverse,List.length_reverse] at j
  have p := finish_run u x z (masks ms++r) (.sep::a') buf
  have done := ((f.trans h).trans j).trans p
  have eq₁ : (maskRow u).reverse ++ .sep :: a' = (ready w (i,u)).reverse ++ a := by
    simp [ready_eq,a',List.reverse_append]
  have eq₂ : .last :: buf = (ready w (i,updateBits ms u v)).reverse ++ o := by
    simp [ready_eq,maskRow,buf,o',List.reverse_append]
  rw [eq₁,eq₂] at done
  exact done.mono (by omega)

end Add
end BitTape.Replay
#print axioms BitTape.Replay.Add.row_run
