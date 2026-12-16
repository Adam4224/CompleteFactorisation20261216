module

public import BitTapeReduce

@[expose] public section

/-! The unmatched record path restores both prefixes, while the
matched path discards the duplicate header. -/
namespace BitTape.Reduce
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

theorem more (a x y t s : L) (h : Cell.last ∉ a) :
    Run .more (bank x (a ++ .last :: y) t s) .restore
      (bank x y (.last :: (a.reverse ++ t)) s) (a.length+1) := by
  induction a generalizing t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    obtain ⟨ne,fresh⟩ := not_or.mp (mt List.mem_cons.mpr h)
    have first : Run .more (bank x (c :: (a ++ .last :: y)) t s) .more
        (bank x (a ++ .last :: y) (c::t) s) 1 := by
      apply Runs.one
      · change (if c = .last then PC.restore else PC.more) = .more
        simp [Ne.symm ne]
      · intro i; cases i <;> rfl
    simpa only [List.nil_append,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.length_cons, Nat.one_add] using first.trans (ih (c::t) fresh)

theorem restore (x y t s : L) :
    Run .restore (bank x y t s) .emit (bank (s.reverse ++ x) y t []) (s.length+1) := by
  induction s generalizing x with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c s ih =>
    have first : Run .restore (bank x y t (c::s)) .restore (bank (c::x) y t s) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using first.trans (ih (c::x))

theorem clear (x y t s : L) :
    Run .clear (bank x y t s) .emit (bank x y t []) (s.length+1) := by
  induction s with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c s ih =>
    have first : Run .clear (bank x y t (c::s)) .clear (bank x y t s) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,Nat.one_add] using first.trans ih

theorem emit (x y t : L) :
    Run .emit (bank x y t []) .fold (bank (t.reverse ++ x) y [] []) (t.length+1) := by
  induction t generalizing x with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have first : Run .emit (bank x y (c::t) []) .emit (bank (c::x) y t []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using first.trans (ih (c::x))

theorem unequal (a x y t s : L) (h : Cell.last ∉ a) :
    Run .more (bank x (a ++ .last :: y) t s) .fold
      (bank (t.reverse ++ a ++ .last :: (s.reverse ++ x)) y [] [])
      (2*a.length+s.length+t.length+4) := by
  have one := more a x y t s h
  have two := one.trans (restore _ _ _ _)
  have three := two.trans (emit _ _ _)
  simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse,List.append_assoc,
    List.singleton_append,List.length_cons,List.length_append,List.length_reverse] at three ⊢
  exact three.mono (by omega)

end BitTape.Reduce
#print axioms BitTape.Reduce.unequal
