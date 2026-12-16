module

public import BitTapeModDivisionValue

@[expose] public section

/-! The long remainder controller has one extra output. At the last
subtract tick it pushes the complement of the final borrow. -/
namespace BitTape.Mod.Div
open BitXHeap (sub subDigit reduce rem)

abbrev Stack := Option Verify.Stack

def wide (q : List Cell) (m : Store Verify.Stack Cell) : Store Stack Cell
  | none => q
  | some i => m i

def store (x d a b r old diff q : List Cell) : Store Stack Cell :=
  wide q (Rem.store x d a b r old diff)

def setup (x d r q : List Cell) : Store Stack Cell := store x d [] [] r [] [] q

def emit : Rem.PC → Rem.PC → Cmd Cell
  | .work (.subtract _ _), .work (.restore _ b) => .push (.bit (!b))
  | _,_ => .stay

def rule : Rule Stack Cell Rem.PC := fun pc v =>
  let z := Rem.rule pc (fun i => v (some i))
  (z.1, fun
    | none => emit pc z.1
    | some i => z.2 i)

theorem stopped : Stopped rule Rem.done := by
  intro v
  exact Prod.ext rfl (funext fun i => by cases i <;> rfl)

private theorem subtract (d s : List Bool) (x a b old diff q : List Cell) (borrow : Bool)
    (width : s.length = d.length+1) :
    Runs rule (.work (.subtract false borrow)) (store x (bits d) a b (bits s) old diff q)
      (.work (.restore false (sub s d borrow).2))
      (store x [] a ((bits d).reverse ++ b) [] ((bits (s.take d.length)).reverse ++ old)
        ((bits ((sub s d borrow).1.take d.length)).reverse ++ diff) (.bit (!(sub s d borrow).2) :: q))
      (d.length+1) := by
  induction d generalizing s borrow b old diff with
  | nil =>
    cases s with
    | nil => simp at width
    | cons c cs =>
      have nil : cs = [] := List.length_eq_zero_iff.mp (by simpa using width)
      subst cs
      exact Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
  | cons e d ih =>
    cases s with
    | nil => simp at width
    | cons c s =>
      let z := subDigit c e borrow
      have len : s.length=d.length+1 := by simpa using width
      have one : Runs rule (.work (.subtract false borrow)) (store x (.bit e :: bits d) a b (.bit c :: bits s) old diff q)
          (.work (.subtract false z.2))
          (store x (bits d) a (.bit e :: b) (bits s) (.bit c :: old) (.bit z.1 :: diff) q) 1 :=
        Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
      have tail := ih s (.bit e :: b) (.bit c :: old) (.bit z.1 :: diff) z.2 len
      simpa [sub,z,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans tail

private theorem restore (x d a b r old diff q : List Cell) (borrow : Bool)
    (oldWidth : old.length=b.length) (diffWidth : diff.length=b.length) :
    Runs rule (.work (.restore false borrow)) (store x d a b r old diff q) (.work (.loop false))
      (store x (b.reverse ++ d) a [] ((if borrow then old.reverse else diff.reverse) ++ r) [] [] q)
      (b.length+1) := by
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
        have one : Runs rule (.work (.restore false borrow)) (store x d a (c :: b) r (u :: old) (v :: diff) q)
            (.work (.restore false borrow))
            (store x (c :: d) a b ((if borrow then u else v) :: r) old diff q) 1 :=
          Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
        have tail := ih (c :: d) ((if borrow then u else v) :: r) old diff
          (by simpa using oldWidth) (by simpa using diffWidth)
        cases borrow <;> simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans tail

theorem digit (d r : List Bool) (b : Bool) (x a q : List Cell) (fit : r.length=d.length) :
    Runs rule (.work (.loop false)) (store x (bits d) (.bit b :: a) [] (bits r) [] [] q)
      (.work (.loop false))
      (store (.bit b :: x) (bits d) a [] (bits (reduce d b r)) [] [] (.bit (qbit d r b) :: q))
      (2*d.length+3) := by
  let s := b :: r
  let z := sub s d false
  have width : s.length=d.length+1 := by simp [s,fit]
  have begin : Runs rule (.work (.loop false)) (store x (bits d) (.bit b :: a) [] (bits r) [] [] q)
      (.work (.subtract false false)) (store (.bit b :: x) (bits d) a [] (bits s) [] [] q) 1 :=
    Runs.one rfl (fun i => by rcases i with _|i <;> first | rfl | (cases i <;> rfl))
  have calcSub := subtract d s (.bit b :: x) a [] [] [] q false width
  simp only [List.append_nil] at calcSub
  have len : (s.take d.length).length = d.length := by simp [width]
  have otherLen : (z.1.take d.length).length = d.length := by simp [z,BitXHeap.sub_length,width]
  have next := restore (.bit b :: x) [] a (bits d).reverse [] (bits (s.take d.length)).reverse
    (bits (z.1.take d.length)).reverse (.bit (!z.2) :: q) z.2 (by simp [len]) (by simp [otherLen])
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,Verify.bits_length] at next
  have choice : (if z.2 then bits (s.take d.length) else bits (z.1.take d.length)) = bits (reduce d b r) := by
    change _ = bits ((if z.2 then s else z.1).take d.length)
    cases z.2 <;> rfl
  rw [choice] at next
  exact ((begin.trans calcSub).trans next).mono (by omega)

end BitTape.Mod.Div
