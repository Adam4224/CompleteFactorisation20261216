module

public import BitTapeTransposeRule

@[expose] public section

/-! Individual transfers used by the four-tape pass proofs. -/
namespace BitTape.Transpose.Control

variable {a cs s o : List Cell} {c : Cell} {b : Bool}

theorem start : Runs rule .start (store (c :: a) cs s o) .detach (store (c :: a) cs s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem start_empty : Runs rule .start (store [] cs s o) .emit (store [] cs s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem detach_cell (valid : c ≠ .mark) : Runs rule .detach (store (c :: a) cs s o)
    .detach (store a cs (c :: s) o) 1 := by
  cases c with
  | mark => exact False.elim (valid rfl)
  | bit | sep | last => exact Runs.one rfl (fun i => by cases i <;> rfl)

theorem detach_mark : Runs rule .detach (store (.mark :: a) cs s o)
    .mount (store a cs (.mark :: s) o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem mount_cell : Runs rule .mount (store a cs (c :: s) o) .mount (store a (c :: cs) s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem mount_empty : Runs rule .mount (store a cs [] o) .pick (store a cs [] o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem pick_bit : Runs rule .pick (store a (.bit b :: cs) s o) .take (store a (.bit b :: cs) s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem pick_last : Runs rule .pick (store a (.last :: cs) s o) .clear (store a (.last :: cs) s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem pick_mark : Runs rule .pick (store a (.mark :: cs) s o) .clear (store a (.mark :: cs) s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem take_bit : Runs rule .take (store a (.bit b :: cs) s o) .copy (store a cs s (.bit b :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem take_mark : Runs rule .take (store a (.mark :: cs) s o) .mount (store a cs (.mark :: s) (.last :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem copy_bit : Runs rule .copy (store a (.bit b :: cs) s o) .copy (store a cs (.bit b :: s) o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem copy_last : Runs rule .copy (store a (.last :: cs) s o) .take (store a cs (.last :: s) o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem clear_last : Runs rule .clear (store a (.last :: cs) s o) .clear (store a cs s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem clear_mark : Runs rule .clear (store a (.mark :: cs) s o) .start (store a cs s (.mark :: o)) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem emit_cell : Runs rule .emit (store a cs s (c :: o)) .emit (store (c :: a) cs s o) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

theorem emit_empty : Runs rule .emit (store a cs s []) .done (store a cs s []) 1 :=
  Runs.one rfl (fun i => by cases i <;> rfl)

end BitTape.Transpose.Control
