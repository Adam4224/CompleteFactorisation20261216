module

public import BitTapeOrderAddRule

@[expose] public section

/-! The common-width scan emits one set of candidate digits per
position, padding an exhausted input in finite control. -/
namespace BitTape.Order.Add
open BitXHeap (subDigit)
open BitTape.Rect (addDigit)

private def more (a b : Bool) (c : Carry) (m : Buffers) : Buffers :=
  mixed (.bit (addDigit a b c.add).1 :: m .add)
    (.bit (subDigit a b c.xy).1 :: m .xy) (.bit (subDigit b a c.yx).1 :: m .yx)

private theorem more_after (n : ℕ) (x y : List Bool) (c : Carry) (m : Buffers) :
    let a := x.headD false
    let b := y.headD false
    after (raw n x.tail y.tail (advance a b c)) (more a b c m) = after (raw (n+1) x y c) m := by
  funext i
  cases i <;> simp [after,pick,raw,more,mixed,bits,List.reverse_append,List.reverse_cons,List.append_assoc]

private theorem one (a b : Bool) (c : Carry) (xs ys : List Bool) (xb yb : List Cell) (m : Buffers)
    (live : xs ≠ [] ∨ ys ≠ []) :
    Runs rule (.scan a b c) (store (bits xs) (bits ys) [] xb yb m)
      (.scan a b (advance (xs.headD false) (ys.headD false) c))
      (store (bits xs.tail) (bits ys.tail) [] (bits (xs.take 1) ++ xb) (bits (ys.take 1) ++ yb)
        (more (xs.headD false) (ys.headD false) c m)) 1 := by
  cases xs <;> cases ys
  · simp at live
  all_goals
    apply Runs.one rfl
    rintro (i|i)
    · cases i <;> rfl
    · cases i with
      | candidate c => cases c <;> rfl
      | _ => rfl

private theorem folded (xs : List Bool) (xb : List Cell) :
    (bits xs.tail).reverse ++ (bits (xs.take 1) ++ xb) = (bits xs).reverse ++ xb := by
  cases xs <;> simp [bits,List.reverse_cons,List.append_assoc]

theorem scan_run (a b : Bool) (c : Carry) (n : ℕ) (xs ys : List Bool) (xb yb : List Cell) (m : Buffers)
    (width : n=max xs.length ys.length) :
    let r := raw n xs ys c
    Runs rule (.scan a b c) (store (bits xs) (bits ys) [] xb yb m)
      (.restoreX (mode a b r.last))
      (store [] [] [] ((bits xs).reverse ++ xb) ((bits ys).reverse ++ yb) (after r m)) (n+1) := by
  induction n generalizing xs ys xb yb c m with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs ys
    apply Runs.one rfl
    rintro (i|i)
    · cases i <;> rfl
    · cases i with
      | candidate k => cases k <;> rfl
      | _ => rfl
  | succ n ih =>
    have active : xs ≠ [] ∨ ys ≠ [] := by
      by_cases h : xs=[]
      · right
        intro g
        simp [h,g] at width
      · exact Or.inl h
    have tail : n=max xs.tail.length ys.tail.length := by
      simp only [List.length_tail]
      omega
    have prev := one a b c xs ys xb yb m active
    have z := ih (advance (xs.headD false) (ys.headD false) c) xs.tail ys.tail
      (bits (xs.take 1) ++ xb) (bits (ys.take 1) ++ yb) (more (xs.headD false) (ys.headD false) c m) tail
    dsimp only at z
    rw [folded,folded,more_after] at z
    exact (prev.trans z).mono (by omega)

theorem restore_x (u : Mode) (x y xb yb : List Cell) (m : Buffers) :
    Runs rule (.restoreX u) (store x y [] xb yb m) (.restoreY u)
      (store (xb.reverse++x) y [] [] yb m) (xb.length+1) := by
  induction xb generalizing x with
  | nil => exact Runs.one rfl (fun _ => rfl)
  | cons h t ih =>
    have go : Runs rule (.restoreX u) (store x y [] (h :: t) yb m) (.restoreX u)
        (store (h :: x) y [] t yb m) 1 := Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using go.trans (ih (h :: x))

theorem restore_y (u : Mode) (x y yb : List Cell) (m : Buffers) :
    Runs rule (.restoreY u) (store x y [] [] yb m) (.emit u true)
      (store x (yb.reverse++y) [] [] [] m) (yb.length+1) := by
  induction yb generalizing y with
  | nil => exact Runs.one rfl (fun _ => rfl)
  | cons h t ih =>
    have go : Runs rule (.restoreY u) (store x y [] [] (h :: t) m) (.restoreY u)
        (store x (h :: y) [] [] t m) 1 := Runs.one rfl (fun i => by rcases i with i|i <;> cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using go.trans (ih (h :: y))

end BitTape.Order.Add
