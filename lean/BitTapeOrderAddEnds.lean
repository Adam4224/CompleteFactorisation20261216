module

public import BitTapeOrderAddScan

@[expose] public section

/-! Only the selected candidate is emitted. Its high zero prefix is
skipped, after which the remaining candidate tapes are cleared together. -/
namespace BitTape.Order.Add

def replace (m : Buffers) (c : Choice) (s : List Cell) : Buffers := Function.update m c s

private theorem emit_one (u : Mode) (leading b : Bool) (v : List Bool)
    (x y o : List Cell) (m : Buffers) :
    Runs rule (.emit u leading) (store x y o [] [] (replace m u.select (bits (b :: v))))
      (.emit u (leading && !b))
      (store x y (if leading && !b then o else .bit b :: o) [] [] (replace m u.select (bits v))) 1 := by
  cases u with
  | mk a z s c =>
    cases c <;> cases leading <;> cases b <;>
      apply Runs.one rfl <;>
      rintro (i|i)
    all_goals
      first
      | cases i <;> rfl
      | cases i with
        | candidate c => cases c <;> rfl
        | _ => rfl

theorem emit_run (u : Mode) (leading : Bool) (v : List Bool) (x y o : List Cell) (m : Buffers) :
    Runs rule (.emit u leading) (store x y o [] [] (replace m u.select (bits v))) (.clear u)
      (store x y ((bits (if leading then Rect.stripHigh v else v)).reverse ++ o) [] []
        (replace m u.select [])) (v.length+1) := by
  induction v generalizing o leading with
  | nil =>
    cases u with
    | mk a z s c =>
      cases c <;> cases leading <;> exact Runs.one rfl (fun _ => rfl)
  | cons b v ih =>
    have h := (emit_one u leading b v x y o m).trans
      (ih (leading && !b) (if leading && !b then o else .bit b :: o))
    cases leading <;> cases b <;>
      simpa [Rect.stripHigh,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using h

private theorem no_clear (u : Mode) (x y o : List Cell) :
    Runs rule (.clear u) (store x y o [] [] blank) (.publish u) (store x y o [] [] blank) 1 :=
  Runs.one rfl (fun _ => rfl)

private theorem occupied (m : Buffers) (e : m≠blank) :
    ((m .add).head?.isNone && (m .xy).head?.isNone && (m .yx).head?.isNone)=false := by
  cases a : m .add <;> cases b : m .xy <;> cases c : m .yx <;> simp [a,b,c]
  exact (e (by funext i; cases i <;> assumption)).elim

private theorem clear_one (u : Mode) (x y o : List Cell) (m : Buffers) (e : m≠blank) :
    Runs rule (.clear u) (store x y o [] [] m) (.clear u) (store x y o [] [] (fun c => (m c).tail)) 1 := by
  have pc := occupied m e
  apply Runs.one
  · simp only [rule,peek,entry,store,pc,Bool.false_eq_true,ite_false]
  · rintro (i|i)
    · simp only [rule,peek,entry,store,pc,Bool.false_eq_true,ite_false,Cmd.act]
    · cases i <;> simp only [rule,peek,entry,store,pc,Bool.false_eq_true,ite_false,Cmd.act]

theorem clear_run (u : Mode) (x y o : List Cell) (m : Buffers) (n : ℕ) (h : ∀ c,(m c).length≤n) :
    Runs rule (.clear u) (store x y o [] [] m) (.publish u) (store x y o [] [] blank) (n+1) := by
  induction n generalizing m with
  | zero =>
    have e : m=blank := by
      funext i
      exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (h i))
    subst m
    exact no_clear u x y o
  | succ n ih =>
    by_cases e : m=blank
    · subst m
      exact (no_clear u x y o).mono (by omega)
    · have rest := ih (fun c => (m c).tail) (fun c => by
        have h' := h c
        rw [List.length_tail]
        omega)
      exact ((clear_one u x y o m e).trans rest).mono (by omega)

theorem publish_run (u : Mode) (x y o : List Cell) :
    Runs rule (.publish u) (store x y o [] [] blank) .done
      (setup (.bit u.leftNeg :: x) (.bit u.rightNeg :: y)
        (.bit (if o.head?.isSome then u.resultNeg else false) :: o)) 1 := by
  apply Runs.one rfl
  rintro (i|i) <;> cases i <;> rfl

end BitTape.Order.Add
