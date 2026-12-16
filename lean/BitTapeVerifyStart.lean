module

public import BitTapeVerifyRule

@[expose] public section

/-! A forward pass records the proper-divisor gate and initializes the
remainder. Restoring just the divisor leaves x ready to read high first. -/
namespace BitTape.Verify
open BitXHeap (sub subDigit encode isZero)

private def containsHigh (first seen : Bool) (d : List Bool) : Bool :=
  seen || (if first then d.tail else d).any id

private theorem contains_cons (first seen b : Bool) (ds : List Bool) :
    containsHigh first seen (b :: ds) = containsHigh false (if first then seen else seen || b) ds := by
  cases first <;> simp [containsHigh,Bool.or_assoc]

private theorem scan (x d : List Bool) (a b r : List Cell) (first high borrow : Bool)
    (width : x.length = d.length) :
    Runs rule (.scan first high borrow) (store (bits x) (bits d) a b r [] [] [])
      (.rewindDiv (containsHigh first high d && (sub d x borrow).2))
      (store [] [] ((bits x).reverse ++ a) ((bits d).reverse ++ b) (List.replicate d.length (.bit false) ++ r) [] [] [])
      (d.length+1) := by
  induction x generalizing d a b r first high borrow with
  | nil =>
    have nd := List.length_eq_zero_iff.mp width.symm
    subst d
    cases first <;> cases high <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c x ih =>
    cases d with
    | nil => simp at width
    | cons e d =>
      have len : x.length = d.length := by simpa using width
      have one : Runs rule (.scan first high borrow)
          (store (.bit c :: bits x) (.bit e :: bits d) a b r [] [] [])
          (.scan false (if first then high else high || e) (subDigit e c borrow).2)
          (store (bits x) (bits d) (.bit c :: a) (.bit e :: b) (.bit false :: r) [] [] []) 1 :=
        Runs.one rfl (fun i => by cases i <;> rfl)
      have more := ih d (.bit c :: a) (.bit e :: b) (.bit false :: r) false
        (if first then high else high || e) (subDigit e c borrow).2 len
      rw [contains_cons]
      simpa [bits,sub,List.reverse_cons,List.replicate_succ',List.append_assoc,Nat.add_left_comm 1] using one.trans more

private theorem rewind (a d b r : List Cell) (gate : Bool) :
    Runs rule (.rewindDiv gate) (store [] d a b r [] [] []) (.loop gate)
      (store [] (b.reverse ++ d) a [] r [] [] []) (b.length+1) := by
  induction b generalizing d with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c b ih =>
    have one : Runs rule (.rewindDiv gate) (store [] d a (c :: b) r [] [] [])
        (.rewindDiv gate) (store [] (c :: d) a b r [] [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: d))

theorem encode_zero (n : ℕ) : encode n 0 = List.replicate n false := by
  induction n <;> simp [encode,List.replicate_succ, *]

def gate (x d : List Bool) : Bool := !isZero d.tail && (sub d x false).2

theorem begin (x d : List Bool) (width : x.length = d.length) :
    Runs rule start (setup (bits x) (bits d) []) (.loop (gate x d))
      (store [] (bits d) (bits x).reverse [] (bits (encode d.length 0)) [] [] []) (2*d.length+2) := by
  have part := scan x d [] [] [] true false false width
  simp only [List.append_nil] at part
  have q := rewind (bits x).reverse [] (bits d).reverse (List.replicate d.length (.bit false)) (gate x d)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,bits_length] at q
  have eq : (containsHigh true false d && (sub d x false).2) = gate x d := by simp [containsHigh,gate,isZero]
  rw [eq] at part
  simpa [start,setup,encode_zero,bits] using (part.trans q).mono (show d.length+1+(d.length+1) ≤ 2*d.length+2 by omega)

theorem zero_scan (x d : List Cell) (r : List Bool) (ok : Bool) :
    Runs rule (.zeroRem ok) (store x d [] [] (bits r) [] [] []) .done
      (setup x d [.bit (ok && isZero r)]) (r.length+1) := by
  induction r generalizing ok with
  | nil =>
    cases ok <;> exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons b r ih =>
    have one : Runs rule (.zeroRem ok) (store x d [] [] (.bit b :: bits r) [] [] [])
        (.zeroRem (ok && !b)) (store x d [] [] (bits r) [] [] []) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [bits,isZero,Bool.and_assoc,Nat.add_left_comm 1] using one.trans (ih (ok && !b))

end BitTape.Verify
