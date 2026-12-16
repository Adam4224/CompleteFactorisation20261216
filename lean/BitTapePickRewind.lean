module

public import BitTapePickRecord

@[expose] public section

namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

namespace Filter

theorem clear (a m s r i : L) :
    Runs rule .clear (bank a m [] [] s r i) .restore (bank [] m [] [] s r i) (a.length+1) := by
  induction a with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons d a ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro j;cases j <;> rfl)).trans ih).mono (by omega)

theorem restore (m s r i : L) :
    Runs rule .restore (bank [] m [] [] s r i) .rows (bank [] (s.reverse++m) [] [] [] r i)
      (s.length+1) := by
  induction s generalizing m with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons d s ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro j;cases j <;> rfl)).trans (ih (d::m))).mono (by omega)

theorem rows (m t r i : L) :
    Runs rule .rows (bank [] m t [] [] r i) .ids (bank [] m (r.reverse++t) [] [] [] i)
      (r.length+1) := by
  induction r generalizing t with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons d r ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro j;cases j <;> rfl)).trans (ih (d::t))).mono (by omega)

theorem ids (m t y i : L) :
    Runs rule .ids (bank [] m t y [] [] i) .done (setup [] m t (i.reverse++y)) (i.length+1) := by
  induction i generalizing y with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons d i ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro j;cases j <;> rfl)).trans (ih (d::y))).mono (by omega)

theorem exit (a m s r i : L) (endList : a=[] ∨ m=[]) :
    Runs rule .test (bank a m [] [] s r i) .done (setup [] (s.reverse++m) r.reverse i.reverse)
      (a.length+s.length+r.length+i.length+5) := by
  have h : Runs rule .test (bank a m [] [] s r i) .clear (bank a m [] [] s r i) 1 := by
    rcases endList with rfl | rfl
    · exact .one rfl (by intro j;cases j <;> rfl)
    · cases a with
      | nil => exact .one rfl (by intro j;cases j <;> rfl)
      | cons d a => cases d <;> exact .one rfl (by intro j;cases j <;> rfl)
  have g := rows (s.reverse++m) [] r i
  have z := ids (s.reverse++m) r.reverse [] i
  rw [List.append_nil] at g z
  exact ((((h.trans (clear _ _ _ _ _)).trans (restore _ _ _ _)).trans g).trans z).mono (by omega)

end Filter
end BitTape.Pick
#print axioms BitTape.Pick.Filter.exit
