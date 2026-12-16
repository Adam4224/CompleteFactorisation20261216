module

public import BitTapeDotRule

@[expose] public section

/-! The initial and final copies use the same reverse buffer. There
is no motion over the saved suffix on the observations tape. -/
namespace BitTape.Dot.Sum
set_option autoImplicit false
set_option maxRecDepth 4096


theorem init_run (x r z d : Cells) :
    Runs rule .init (bank x [] r z d)
      .load (bank x [] (z.reverse++r) [] d) (z.length+1) := by
  induction z generalizing r with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c z ih =>
    have h := ih (c::r)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem load_run (x a r z d : Cells) :
    Runs rule .load (bank x a r z d)
      .read (bank x (r.reverse++a) [] (r.reverse++z) d) (r.length+1) := by
  induction r generalizing a z with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c r ih =>
    have h := ih (c::a) (c::z)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem initial (x z d : Cells) :
    Runs rule .init (setup x z d) .read (bank x z [] z d) (2*z.length+2) := by
  have h := (init_run x [] z d).trans (load_run x [] (z.reverse++[]) [] d)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  exact h.mono (by omega)

theorem close_run (a r z d : Cells) :
    Runs rule .close (bank [] a r z d)
      .emit (bank [] [] (a.reverse++r) z d) (a.length+1) := by
  induction a generalizing r with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    have h := ih (c::r)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem emit_run (r z d : Cells) :
    Runs rule .emit (bank [] [] r z d) .done (setup [] z (r.reverse++d)) (r.length+1) := by
  induction r generalizing d with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c r ih =>
    have h := ih (c::d)
    simp only [List.reverse_cons,List.append_assoc,List.cons_append,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem finish (a z d : Cells) :
    Runs rule .read (bank [] a [] z d) .done (setup [] z (a++d)) (2*a.length+3) := by
  have h : Runs rule .read (bank [] a [] z d) .close (bank [] a [] z d) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have run := (h.trans (close_run a [] z d)).trans (emit_run (a.reverse++[]) z d)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at run
  exact run.mono (by omega)

end BitTape.Dot.Sum
#print axioms BitTape.Dot.Sum.finish
