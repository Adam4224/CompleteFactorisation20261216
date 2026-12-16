module

public import BitTapeScaleMathRule

@[expose] public section

/-! Linear transfers for the column generator. The extra tick in each
bound checks the empty source and changes the control state. -/
namespace BitTape.Column
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem turn (s m a y x n z : L) :
    Run .turn (bank s m a [] x y n z [])
        .test (bank s m a [] (y.reverse++x) [] n z []) (y.length+1) := by
  induction y generalizing x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c y ih =>
    have t : Run .turn (bank s m a [] x (c::y) n z [])
        .turn (bank s m a [] (c::x) y n z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans (ih (c::x))

theorem back (s m a b x n z : L) :
    Run .back (bank s m a b x [] n z [])
        .test (bank s (b.reverse++m) a [] x [] n z []) (b.length+1) := by
  induction b generalizing m with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c b ih =>
    have t : Run .back (bank s m a (c::b) x [] n z [])
        .back (bank s (c::m) a b x [] n z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans (ih (c::m))

theorem erase (s m a x z : L) :
    Run .erase (bank s m a [] x [] [] z [])
        .start (bank s m a [] [] [] [] z []) (x.length+1) := by
  induction x with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c x ih =>
    have t : Run .erase (bank s m a [] (c::x) [] [] z [])
        .erase (bank s m a [] x [] [] z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans ih

theorem rewind (s m a z : L) :
    Run .rewind (bank s m a [] [] [] [] z [])
        .unwind (bank (a.reverse++s) m [] [] [] [] [] z []) (a.length+1) := by
  induction a generalizing s with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    have t : Run .rewind (bank s m (c::a) [] [] [] [] z [])
        .rewind (bank (c::s) m a [] [] [] [] z []) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans (ih (c::s))

theorem unwind (s m z o : L) :
    Run .unwind (bank s m [] [] [] [] [] z o)
        .done (bank s m [] [] [] [] [] [] (z.reverse++o)) (z.length+1) := by
  induction z generalizing o with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons c z ih =>
    have t : Run .unwind (bank s m [] [] [] [] [] (c::z) o)
        .unwind (bank s m [] [] [] [] [] z (c::o)) 1 :=
      .one rfl (by intro i; cases i <;> rfl)
    simpa [Nat.add_comm 1] using t.trans (ih (c::o))

theorem finish (s m z : L) :
    Run .start (bank [] m s.reverse [] [] [] [] z.reverse [])
        .done (setup s m z) (s.length + z.length + 3) := by
  have t : Run .start (bank [] m s.reverse [] [] [] [] z.reverse [])
      .rewind (bank [] m s.reverse [] [] [] [] z.reverse []) 1 :=
    .one rfl (by intro i; cases i <;> rfl)
  have r := t.trans (rewind [] m s.reverse z.reverse)
  have u := unwind s m z.reverse []
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at r u
  exact (r.trans u).mono (by omega)

end BitTape.Column
#print axioms BitTape.Column.finish
