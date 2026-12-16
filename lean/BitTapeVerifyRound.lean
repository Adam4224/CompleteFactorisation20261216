module

public import BitTapeVerifyRule

@[expose] public section

/-! Compute both possible low remainders in one subtraction pass.
The high bit decides the borrow, and the rewind takes the chosen tape. -/
namespace BitTape.Verify
open BitXHeap (sub subDigit reduce)

theorem reduce_width (d : List Bool) (digit : Bool) (r : List Bool) (h : r.length = d.length) :
    (reduce d digit r).length = d.length := by
  dsimp only [reduce]
  split <;> simp [h,Nat.min_eq_left]

private theorem subtract (d s : List Bool) (x a b old diff : List Cell) (gate borrow : Bool)
    (width : s.length = d.length+1) :
    Runs rule (.subtract gate borrow) (store x (bits d) a b (bits s) old diff [])
      (.restore gate (sub s d borrow).2)
      (store x [] a ((bits d).reverse ++ b) [] ((bits (s.take d.length)).reverse ++ old)
        ((bits ((sub s d borrow).1.take d.length)).reverse ++ diff) []) (d.length+1) := by
  induction d generalizing s borrow b old diff with
  | nil =>
    cases s with
    | nil => simp at width
    | cons c cs =>
      have nil : cs = [] := List.length_eq_zero_iff.mp (by simpa using width)
      subst cs
      exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons e d ih =>
    cases s with
    | nil => simp at width
    | cons c s =>
      let z := subDigit c e borrow
      have len : s.length = d.length+1 := by simp only [List.length_cons] at width; omega
      have one : Runs rule (.subtract gate borrow) (store x (.bit e :: bits d) a b (.bit c :: bits s) old diff [])
          (.subtract gate z.2) (store x (bits d) a (.bit e :: b) (bits s) (.bit c :: old) (.bit z.1 :: diff) []) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have next := ih s (.bit e :: b) (.bit c :: old) (.bit z.1 :: diff) z.2 len
      simpa [sub,z,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans next

private theorem restore (x d a b r old diff : List Cell) (gate borrow : Bool)
    (oldWidth : old.length = b.length) (diffWidth : diff.length = b.length) :
    Runs rule (.restore gate borrow) (store x d a b r old diff []) (.loop gate)
      (store x (b.reverse ++ d) a [] ((if borrow then old.reverse else diff.reverse) ++ r) [] [] []) (b.length+1) := by
  induction b generalizing d r old diff with
  | nil =>
    have eo := List.length_eq_zero_iff.mp oldWidth
    have ed := List.length_eq_zero_iff.mp diffWidth
    subst old diff
    cases borrow <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c b ih =>
    cases old with
    | nil => simp at oldWidth
    | cons u old =>
      cases diff with
      | nil => simp at diffWidth
      | cons v diff =>
        have one : Runs rule (.restore gate borrow) (store x d a (c :: b) r (u :: old) (v :: diff) [])
            (.restore gate borrow) (store x (c :: d) a b ((if borrow then u else v) :: r) old diff []) 1 :=
          Runs.one rfl (fun i => by cases i <;> rfl)
        have more := ih (c :: d) ((if borrow then u else v) :: r) old diff (by simpa using oldWidth) (by simpa using diffWidth)
        cases borrow <;> simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans more

theorem digit (d r : List Bool) (b gate : Bool) (x a : List Cell) (fit : r.length = d.length) :
    Runs rule (.loop gate) (store x (bits d) (.bit b :: a) [] (bits r) [] [] []) (.loop gate)
      (store (.bit b :: x) (bits d) a [] (bits (reduce d b r)) [] [] []) (2*d.length+3) := by
  let s := b :: r
  let z := sub s d false
  have width : s.length = d.length+1 := by simp [s,fit]
  have begin : Runs rule (.loop gate) (store x (bits d) (.bit b :: a) [] (bits r) [] [] [])
      (.subtract gate false) (store (.bit b :: x) (bits d) a [] (bits s) [] [] []) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  have subRun := subtract d s (.bit b :: x) a [] [] [] gate false width
  simp only [List.append_nil] at subRun
  have len : (s.take d.length).length = d.length := by simp [width]
  have otherLen : (z.1.take d.length).length = d.length := by simp [z,BitXHeap.sub_length,width]
  have next := restore (.bit b :: x) [] a (bits d).reverse [] (bits (s.take d.length)).reverse
    (bits (z.1.take d.length)).reverse gate z.2 (by simp [len]) (by simp [otherLen])
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,bits_length] at next
  have choice : (if z.2 then bits (s.take d.length) else bits (z.1.take d.length)) = bits (reduce d b r) := by
    change _ = bits ((if z.2 then s else z.1).take d.length)
    cases z.2 <;> rfl
  rw [choice] at next
  exact ((begin.trans subRun).trans next).mono (by omega)

end BitTape.Verify
