module

public import BitTapeOrderReduce
public import BitTapeOrderAdd

@[expose] public section

/-! In-place order product. The accumulator is consumed and replenished.
The multiplier and monic modulus coefficients are both restored. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)


theorem addition : AddSpec Add.block :=
  fun A x y => ⟨_,Add.exec x y,Add.price_le A x y⟩

open BitTape.Order.Stream.Convolution (Bank tapes)

def toConv : Link Add.Port Bank where
  toSlot
    | .x => some .p
    | .y => some .q
    | .out => some .work
  fromSlot
    | .p => some .x
    | .q => some .y
    | .work => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def toReduce : Link Add.Port Bank where
  toSlot
    | .x => some .work
    | .y => some .accum
    | .out => some .p
  fromSlot
    | .work => some .x
    | .accum => some .y
    | .p => some .out
    | _ => none
  forward := by intro i j h; cases i <;> cases h <;> rfl
  backward := by intro i j h; cases i <;> cases h <;> rfl

def multiply : Block Port :=
  Convolution.binding.subcall
    ((toConv.subcall (convolve Add.block)).seq (toReduce.subcall (reduce Add.block)))

theorem multiply_exec (A : ℕ) (l p q : Word) (pos : 0<l.length) :
    multiply.Exec (Add.bank (word p) (word q) (word l))
      (Add.bank (word (multiplyRun A l p q).1) (word q) (word l))
      (3*(word p).length+2*(word l).length+24*(multiplyRun A l p q).2+9) := by
  let m := tapes (word p) (word q) (word l) [] [] []
  let v := tapes [] (word q) (word l) [] (word (convolveRun A p q).1) []
  let s := tapes (word (multiplyRun A l p q).1) (word q) (word l) [] [] []
  have a := toConv.subrun (m:=m) (s:=v) (convolve_exec addition A p q)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have b := toReduce.subrun (m:=v) (s:=s) (reduce_exec addition A l (convolveRun A p q).1 pos)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  apply Block.Exec.mono (Convolution.binding.subrun (a.seq b) (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e))
  simp only [multiplyRun]
  omega

theorem nonempty_convolve (A : ℕ) (p q : Word) (h : p ≠ []) :
    (convolveRun A p q).1 ≠ [] := by
  cases p with
  | nil => contradiction
  | cons x p =>
    intro e
    have eq := congrArg List.length e
    simp only [convolveRun,add_value,add_length,List.length_cons,List.length_nil] at eq
    omega

theorem multiply_lengths (A : ℕ) (l p q : Word) (pos : 0<l.length) (hp : p≠[]) (hq : q≠[]) :
    (word p).length + (word q).length + (word l).length + 2 ≤ 2*(multiplyRun A l p q).2 := by
  have u := convolve_length A p q hq
  have v := reduce_low A l _ pos (nonempty_convolve A p q hp)
  have w : (word q).length+1 ≤ (convolveRun A p q).2 := by
    cases p with
    | nil => contradiction
    | cons x p =>
      have t := scale_lengths A x q
      simp only [convolveRun]
      omega
  simp only [multiplyRun]
  omega

theorem multiply_run (A : ℕ) (l p q : Word) (pos : 0<l.length) (hp : p≠[]) (hq : q≠[]) :
    multiply.Exec (Add.bank (word p) (word q) (word l))
      (Add.bank (word (multiplyRun A l p q).1) (word q) (word l))
      (30*(multiplyRun A l p q).2) := by
  have u := convolve_length A p q hq
  have v := reduce_low A l _ pos (nonempty_convolve A p q hp)
  apply (multiply_exec A l p q pos).mono
  simp only [multiplyRun]
  omega

theorem multiply_paid (A : ℕ) (l p q : Word) (pos : 0<l.length) (hp : p≠[]) (hq : q≠[]) :
    multiply.Paid (Add.bank (word p) (word q) (word l))
      (Add.bank (word (multiplyRun A l p q).1) (word q) (word l))
      (60*(multiplyRun A l p q).2) := by
  simpa only [← Nat.mul_assoc] using (multiply_run A l p q pos hp hq).paid

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.multiply_paid
