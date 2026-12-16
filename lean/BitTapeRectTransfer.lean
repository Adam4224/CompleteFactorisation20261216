module

public import BitTapeRectRound

@[expose] public section

/-! Workspace initialization, the final accumulator flush, and the
linear reversals that restore the input and canonicalize the output. -/
namespace BitTape.Rect

private theorem seed_scan (canonical : Bool) (x y r u : List Cell) :
    Runs (rule canonical) .seed (store x y [] r u [] []) .rewindSeed
      (store x [] [] (y.reverse ++ r) (List.replicate y.length (.bit false) ++ u) [] [])
      (y.length+1) := by
  induction y generalizing r u with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs (rule canonical) .seed (store x (c :: cs) [] r u [] []) .seed
        (store x cs [] (c :: r) (.bit false :: u) [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.replicate_succ',List.append_assoc,Nat.add_left_comm 1] using
      one.trans (ih (c :: r) (.bit false :: u))

private theorem rewind_seed (canonical : Bool) (x y r u : List Cell) :
    Runs (rule canonical) .rewindSeed (store x y [] r u [] []) .loop
      (store x (r.reverse ++ y) [] [] u [] []) (r.length+1) := by
  induction r generalizing y with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs (rule canonical) .rewindSeed (store x y [] (c :: cs) u [] []) .rewindSeed
        (store x (c :: y) [] cs u [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: y))

theorem seed_run (canonical : Bool) (x y : List Bool) :
    Runs (rule canonical) .seed (setup (bits x) (bits y) []) .loop
      (setup (bits x) (bits y) (bits (List.replicate y.length false))) (2*y.length+2) := by
  have a := seed_scan canonical (bits x) (bits y) [] []
  have b := rewind_seed canonical (bits x) [] (bits y).reverse (List.replicate y.length (.bit false))
  simp only [List.append_nil,bits_length] at a
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,bits_length] at b
  have h := a.trans b
  simpa [setup,bits,List.map_replicate] using h.mono (show y.length+1+(y.length+1) ≤ 2*y.length+2 by omega)

theorem flush (canonical : Bool) (x y l u o : List Cell) :
    Runs (rule canonical) .flush (store x y l [] u [] o) .restoreLeft
      (store x y l [] [] [] (u.reverse ++ o)) (u.length+1) := by
  induction u generalizing o with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs (rule canonical) .flush (store x y l [] (c :: cs) [] o) .flush
        (store x y l [] cs [] (c :: o)) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: o))

theorem restore_left (canonical : Bool) (x y l u o : List Cell) :
    Runs (rule canonical) .restoreLeft (store x y l [] u [] o) (.emit canonical)
      (store (l.reverse ++ x) y [] [] u [] o) (l.length+1) := by
  induction l generalizing x with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs (rule canonical) .restoreLeft (store x y (c :: cs) [] u [] o) .restoreLeft
        (store (c :: x) y cs [] u [] o) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: x))

theorem emit (canonical skip : Bool) (x y u : List Cell) (out : List Bool) :
    Runs (rule canonical) (.emit skip) (store x y [] [] u [] (bits out)) .done
      (setup x y ((bits (if skip then stripHigh out else out)).reverse ++ u)) (out.length+1) := by
  induction out generalizing skip u with
  | nil => cases skip <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons b out ih =>
    cases b with
    | false =>
      cases skip with
      | false =>
        have one : Runs (rule canonical) (.emit false) (store x y [] [] u [] (.bit false :: bits out))
            (.emit false) (store x y [] [] (.bit false :: u) [] (bits out)) 1 :=
          Runs.one rfl (fun i => by cases i <;> rfl)
        simpa [bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using
          one.trans (ih false (.bit false :: u))
      | true =>
        have one : Runs (rule canonical) (.emit true) (store x y [] [] u [] (.bit false :: bits out))
            (.emit true) (store x y [] [] u [] (bits out)) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
        simpa [stripHigh,bits,Nat.add_left_comm 1] using one.trans (ih true u)
    | true =>
      have one : Runs (rule canonical) (.emit skip) (store x y [] [] u [] (.bit true :: bits out))
          (.emit false) (store x y [] [] (.bit true :: u) [] (bits out)) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
      cases skip <;> simpa [stripHigh,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using
        one.trans (ih false (.bit true :: u))

end BitTape.Rect
