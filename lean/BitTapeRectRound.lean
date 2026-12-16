module

public import BitTapeRectRule

@[expose] public section

/-! A round writes the low sum digit to the output and places the
remaining digits into the next accumulator. Both short streams rewind
at the same time. -/
namespace BitTape.Rect

@[simp] theorem bits_length (xs : List Bool) : (bits xs).length = xs.length := List.length_map _

private theorem add_tail (canonical enable carry : Bool) (x y : List Bool) (a l r v o : List Cell)
    (width : x.length = y.length) :
    Runs (rule canonical) (.add enable carry false) (store a (bits y) l r (bits x) v o)
      .rewindPair (store a [] l ((bits y).reverse ++ r) [] ((bits (sumBits enable carry x y)).reverse ++ v) o)
      (x.length+1) := by
  induction x generalizing y carry r v with
  | nil =>
    have nil := List.length_eq_zero_iff.mp width.symm
    subst y
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x xs ih =>
    cases y with
    | nil => simp at width
    | cons y ys =>
      let d := addDigit x (enable && y) carry
      have same : xs.length = ys.length := by simpa using width
      have one : Runs (rule canonical) (.add enable carry false)
          (store a (.bit y :: bits ys) l r (.bit x :: bits xs) v o) (.add enable d.2 false)
          (store a (bits ys) l (.bit y :: r) (bits xs) (.bit d.1 :: v) o) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have later := ih d.2 ys (.bit y :: r) (.bit d.1 :: v) same
      simpa [bits,sumBits,d,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans later

private theorem add_first (canonical enable carry : Bool) (x y : List Bool) (a l o : List Cell)
    (width : x.length = y.length) :
    let s := sumBits enable carry x y
    Runs (rule canonical) (.add enable carry true) (store a (bits y) l [] (bits x) [] o)
      .rewindPair (store a [] l (bits y).reverse [] (bits s.tail).reverse (.bit (s.headD false) :: o))
      (x.length+1) := by
  intro s
  cases x with
  | nil =>
    have nil := List.length_eq_zero_iff.mp width.symm
    subst y
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons x xs =>
    cases y with
    | nil => simp at width
    | cons y ys =>
      let d := addDigit x (enable && y) carry
      have same : xs.length = ys.length := by simpa using width
      have one : Runs (rule canonical) (.add enable carry true)
          (store a (.bit y :: bits ys) l [] (.bit x :: bits xs) [] o) (.add enable d.2 false)
          (store a (bits ys) l [.bit y] (bits xs) [] (.bit d.1 :: o)) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have later := add_tail canonical enable d.2 xs ys a l [.bit y] [] (.bit d.1 :: o) same
      simpa [s,sumBits,bits,d,List.reverse_cons,Nat.add_left_comm 1] using one.trans later

private theorem rewind_pair (canonical : Bool) (a y l r u v o : List Cell) (same : r.length = v.length) :
    Runs (rule canonical) .rewindPair (store a y l r u v o) .loop
      (store a (r.reverse ++ y) l [] (v.reverse ++ u) [] o) (r.length+1) := by
  induction r generalizing y u v with
  | nil =>
    have nil := List.length_eq_zero_iff.mp same.symm
    subst v
    exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c r ih =>
    cases v with
    | nil => simp at same
    | cons d v =>
      have len : r.length = v.length := by simpa using same
      have one : Runs (rule canonical) .rewindPair (store a y l (c :: r) u (d :: v) o)
          .rewindPair (store a (c :: y) l r (d :: u) v o) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
      simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: y) (d :: u) v len)

theorem round (canonical b : Bool) (x y u : List Bool) (l o : List Cell) (same : u.length = y.length) :
    let s := sumBits b false u y
    Runs (rule canonical) .loop (store (bits (b :: x)) (bits y) l [] (bits u) [] o) .loop
      (store (bits x) (bits y) (.bit b :: l) [] (bits s.tail) [] (.bit (s.headD false) :: o)) (2*y.length+3) := by
  intro s
  have h₀ : Runs (rule canonical) .loop (store (bits (b :: x)) (bits y) l [] (bits u) [] o) (.add b false true)
      (store (bits x) (bits y) (.bit b :: l) [] (bits u) [] o) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
  have h₁ := add_first canonical b false u y (bits x) (.bit b :: l) o same
  have len : s.tail.length = y.length := by
    rw [List.length_tail,show s.length = u.length+1 from sum_length b false u y same,same]
    omega
  have fit : (bits y).reverse.length = (bits s.tail).reverse.length := by simp [len]
  have h₂ := rewind_pair canonical (bits x) [] (.bit b :: l) (bits y).reverse [] (bits s.tail).reverse
    (.bit (s.headD false) :: o) fit
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,bits_length] at h₂
  exact ((h₀.trans h₁).trans h₂).mono (by omega)

end BitTape.Rect
