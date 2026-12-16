module

public import BitTapeScaleRunCore

@[expose] public section

/-! Each rewind pops a cell per tick, including the final blank check.
Both streams are exhausted when the final rewind starts. -/
namespace BitTape.ScaleRun
set_option autoImplicit false
set_option maxRecDepth 4096



theorem rewindRows_run (e x a b o y : List Cell) :
    Runs rule .rewindRows (bank e x a b o y)
      .rewindMasks (bank (a.reverse++e) x [] b o y) (a.length+1) := by
  induction a generalizing e with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d a ih =>
    have h := ih (d::e)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewindMasks_run (e x a b o y : List Cell) :
    Runs rule .rewindMasks (bank e x a b o y)
      .rewindBuffer (bank e (b.reverse++x) a [] o y) (b.length+1) := by
  induction b generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d b ih =>
    have h := ih (d::x)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewindBuffer_run (e x a b o y : List Cell) :
    Runs rule .rewindBuffer (bank e x a b o y)
      .done (bank e x a b [] (o.reverse++y)) (o.length+1) := by
  induction o generalizing y with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d o ih =>
    have h := ih (d::y)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewind_run (a b o : List Cell) :
    Runs rule .start (bank [] [] a b o [])
      .done (setup a.reverse b.reverse o.reverse)
      (a.length+b.length+o.length+4) := by
  have h : Runs rule .start (bank [] [] a b o []) .rewindRows (bank [] [] a b o []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have p := rewindRows_run [] [] a b o []
  have q := rewindMasks_run (a.reverse++[]) [] [] b o []
  have r := rewindBuffer_run (a.reverse++[]) (b.reverse++[]) [] [] o []
  have z := ((h.trans p).trans q).trans r
  simp only [List.append_nil] at z
  exact z.mono (by omega)

end BitTape.ScaleRun
#print axioms BitTape.ScaleRun.rewind_run
