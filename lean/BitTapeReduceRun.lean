module

public import BitTapeReduceHead
public import BitTapeReduceReverse
public import BitTapeCompile

@[expose] public section

/-! Run the last-to-first fold and return the combined stream, with
all scratch tapes empty. Arbitrary coefficient width, including zero. -/
namespace BitTape.Reduce
set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

def Fit (w k : ℕ) (xs : List Row) := ∀ x ∈ xs, x.1 < 2^w ∧ x.2.length=k

variable {w k : ℕ} {a : Row} {xs : List Row}

theorem fit_cons : Fit w k (a::xs) ↔ (a.1 < 2^w ∧ a.2.length=k) ∧ Fit w k xs := by
  simp [Fit]

theorem insert_fit (ok : a.1 < 2^w ∧ a.2.length=k) (fit : Fit w k xs) :
    Fit w k (insert a xs) := by
  cases xs with
  | nil => simpa [Fit,insert] using ok
  | cons b bs =>
    rw [insert]
    split
    · obtain ⟨hb,t⟩ := fit_cons.mp fit
      exact fit_cons.mpr ⟨⟨ok.1,by simp [plus,List.length_zipWith,ok.2,hb.2]⟩,t⟩
    · exact fit_cons.mpr ⟨ok,fit⟩

theorem squash_fit (fit : Fit w k xs) : Fit w k (squash xs) := by
  induction xs with
  | nil => exact fit
  | cons a xs ih =>
    obtain ⟨ha,t⟩ := fit_cons.mp fit
    exact insert_fit ha (ih t)

theorem one_row (ok : a.1 < 2^w ∧ a.2.length=k) (fit : Fit w k xs) (y : L) :
    Run .fold (bank (output w xs) (row w a ++ y) [] []) .fold
      (bank (output w (insert a xs)) y [] []) (4*((row w a).length+1)) := by
  cases xs with
  | nil =>
    have first : Run .fold (bank [] (row w a ++ y) [] []) .more (bank [] (row w a ++ y) [] []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [row,List.append_assoc,List.singleton_append] at first
    have h := first.trans (unequal _ [] y [] [] (no_last w a))
    simp only [insert,output_eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,row,
      List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append,List.length_nil] at h ⊢
    exact h.mono (by simp only [List.length_append,List.length_singleton]; omega)
  | cons b bs =>
    obtain ⟨hb,_⟩ := fit_cons.mp fit
    have h := nonempty a b w (output w bs) y ok.1 hb.1 (ok.2.trans hb.2.symm)
    by_cases e : a.1=b.1 <;>
      simpa only [insert,e,ite_true,ite_false,output_eq,List.flatMap_cons] using h

theorem fold (fit : Fit w k xs) (y : L) :
    Run .fold (bank [] (output w xs.reverse ++ y) [] []) .fold
      (bank (output w (squash xs)) y [] []) (4*((output w xs).length+xs.length)) := by
  induction xs generalizing y with
  | nil => exact Runs.refl _ _
  | cons a xs ih =>
    obtain ⟨ok,t⟩ := fit_cons.mp fit
    have h := (ih t (row w a ++ y)).trans (one_row ok (squash_fit t) y)
    change Run _ _ _ (bank (output w (insert a (squash xs))) _ [] []) _
    simp only [output_eq,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,List.length_append,List.length_cons] at h ⊢
    exact h.mono (by omega)

def price (xs : List Row) (w : ℕ) := 6*(output w xs).length+5*xs.length+2

theorem run (fit : Fit w k xs) :
    Run .start (setup (output w xs)) .done (setup (output w (squash xs))) (price xs w) := by
  have a := (reverse_all w xs []).trans (fold fit [])
  have endStep : Run .fold (setup (output w (squash xs))) .done
      (setup (output w (squash xs))) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  apply (a.trans endStep).mono
  unfold price
  omega

theorem halts (fit : Fit w k xs) (p : ℕ) (r : Stream) :
    (compile rule .done).Halts r (enter .start (setup (output w xs)) p)
      (enter .done (setup (output w (squash xs))) p) (2*price xs w) :=
  (run fit).halts stopped p r

end BitTape.Reduce
#print axioms BitTape.Reduce.run
#print axioms BitTape.Reduce.halts
