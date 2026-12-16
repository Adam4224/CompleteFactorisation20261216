module

public import BitTapeReduce

@[expose] public section

/-! Every record is reversed twice while building the right-fold tape.
Both passes are charged, including the empty-stack tests. -/
namespace BitTape.Reduce
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem grab (a x y t : L) (h : Cell.last ∉ a) :
    Run .start (bank (a ++ .last :: x) y t []) .flip
      (bank x y (.last :: (a.reverse ++ t)) []) (a.length+1) := by
  induction a generalizing t with
  | nil =>
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    obtain ⟨ne,fresh⟩ := not_or.mp (mt List.mem_cons.mpr h)
    have first : Run .start (bank (c :: (a ++ .last :: x)) y t []) .start
        (bank (a ++ .last :: x) y (c::t) []) 1 := by
      apply Runs.one
      · change (if c = .last then PC.flip else PC.start) = .start
        simp [Ne.symm ne]
      · intro i; cases i <;> rfl
    have r := first.trans (ih (c::t) fresh)
    simpa only [List.nil_append,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons, Nat.one_add] using r

theorem flip (x y t : L) :
    Run .flip (bank x y t []) .start (bank x (t.reverse ++ y) [] []) (t.length+1) := by
  induction t generalizing y with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have first : Run .flip (bank x y (c::t) []) .flip (bank x (c::y) t []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using first.trans (ih (c::y))

theorem reverse_row (w : ℕ) (a : Row) (x y : L) :
    Run .start (bank (row w a ++ x) y [] []) .start (bank x (row w a ++ y) [] [])
      (2*(row w a).length+1) := by
  have read := grab (recBody w a) x y [] (no_last w a)
  have rev : Cell.last :: ((recBody w a).reverse ++ []) = (row w a).reverse := by simp [row]
  rw [rev] at read
  have run := read.trans (flip _ _ _)
  rw [List.reverse_reverse,List.length_reverse] at run
  simp only [row,List.append_assoc,List.singleton_append] at run ⊢
  apply run.mono
  simp only [List.length_append,List.length_singleton]
  omega

theorem reverse_all (w : ℕ) (xs : List Row) (y : L) :
    Run .start (bank (output w xs) y [] []) .fold
      (bank [] (output w xs.reverse ++ y) [] []) (2*(output w xs).length+xs.length+1) := by
  simp only [output_eq]
  induction xs generalizing y with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons a xs ih =>
    have run := (reverse_row w a (xs.flatMap (row w)) y).trans (ih (row w a ++ y))
    simp only [List.flatMap_cons,List.reverse_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.length_append,List.length_cons]
    exact run.mono (by omega)

end BitTape.Reduce
#print axioms BitTape.Reduce.reverse_all
