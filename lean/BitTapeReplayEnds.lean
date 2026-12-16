module

public import BitTapeReplayRule

@[expose] public section

/-! Discard precisely the consumed coefficient block even when
there are no coordinates. Remaining coefficients stay on tape. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024
namespace Add
open ScaleRun (Block masks maskRow masks_cons)
variable {u m v : List Bool} {ms : Block}


theorem discard (t : L) (ok : .mark ∉ t) (r a o : L) :
    Runs rule .discard (bank [] [] (t++ .mark::r) a [] o)
      .rewindX (bank [] [] r a [] o) (t.length+1) := by
  induction t with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have neq : c≠.mark := fun h=>ok (h ▸ List.mem_cons_self)
    have h := ih (fun m=>ok (List.mem_cons_of_mem _ m))
    rw [List.cons_append,List.length_cons]
    exact ((Runs.one (by cases c <;> first | rfl | contradiction)
      (by intro i; cases c <;> cases i <;> rfl)).trans h).mono (by omega)

theorem rewind_x (x r a o : L) :
    Runs rule .rewindX (bank x [] r a [] o)
      .rewindZ (bank (a.reverse++x) [] r [] [] o) (a.length+1) := by
  induction a generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    have h := ih (c::x)
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem rewind_z (x z r o : L) :
    Runs rule .rewindZ (bank x z r [] [] o)
      .done (setup x (o.reverse++z) r) (o.length+1) := by
  induction o generalizing z with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c o ih =>
    have h := ih (c::z)
    simp only [List.cons_append,List.reverse_cons,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem empty_run (ms : Block) (r a o : L) :
    Runs rule .start (bank [] [] (masks ms++r) a [] o)
      .done (setup a.reverse o.reverse r)
      (a.length+o.length+(masks ms).length+3) := by
  have go : Runs rule .start (bank [] [] (masks ms++r) a [] o)
      .discard (bank [] [] (masks ms++r) a [] o) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have d := discard (ms.flatMap maskRow) (by simp [maskRow,bits]) r a o
  have x := rewind_x [] r a o
  have z := rewind_z (a.reverse++[]) [] r o
  simp only [masks,List.append_assoc,List.cons_append,List.nil_append] at go ⊢
  have h := ((go.trans d).trans x).trans z
  simp only [List.append_nil] at h
  exact h.mono (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)

end Add
end BitTape.Replay
#print axioms BitTape.Replay.Add.empty_run
