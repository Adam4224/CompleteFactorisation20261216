module

public import BitTapeOrderReduceStep

@[expose] public section

/-! Physical high-to-low Horner reduction on canonical ordered words. -/
namespace BitTape.Order.Stream
open LiteralPublicOrder BitPublicOrderClock
open BitTape.Order.Add (term Port)

namespace Horner
open BitTape.Order.Stream.Convolution (Bank tapes live)


theorem rows {P : Block Port} (hp : AddSpec P) (A : ℕ) (l p r : Word) (pos : 0<l.length)
    {v : Store Bank Cell} {n : ℕ}
    (h : ((row P).loop .rev).Exec (live l (reduceRun A l p).1 r) v n) :
    ((row P).loop .rev).Exec (live l (zeros l.length) (r++p)) v
      (10*(reduceRun A l p).2+n) := by
  induction p generalizing r n with
  | nil =>
    rw [List.append_nil]
    exact h.mono (by omega)
  | cons x p ih =>
    have size : (reduceRun A l p).1.length = l.length := by
      rw [reduce_value]
      exact reduce_length l p pos
    have step := row_exec hp A l (reduceRun A l p).1 r size pos x
    have test : live l (reduceRun A l p).1 (r++[x]) .rev ≠ [] := by
      change (word (r++[x])).reverse ≠ []
      simp [record,term,Rect.Signed.tape]
    have more := ih (r++[x]) (step.iter test h)
    rw [List.append_assoc,List.singleton_append] at more
    simp only [reduceRun]
    exact more.mono (by omega)

def block (P : Block Port) :=
  Convolution.binding.subcall (((Convolution.turn.subcall (Shift.action (.turn false))).seq
    (action .zeros)).seq ((row P).loop .rev))

theorem step_lengths (A : ℕ) (l p : Word) (h : p.length=l.length) (pos : 0<l.length) (x : ℤ) :
    width x + 1 + (word l).length + 1 ≤ (stepRun A l p x).2 := by
  let z := -((p.getLast?).getD 0)
  have same : (x::p.dropLast).length = (scaleRun A z l).1.length := by
    rw [scale_value]
    simp only [LiteralPublicOrder.scale,List.length_map,List.length_cons,List.length_dropLast]
    omega
  have a := add_equal_lengths A (x::p.dropLast) _ same
  simp only [word_cons,List.length_append,record_length] at a
  have s := scale_lengths A z l
  unfold stepRun
  change _ ≤ (scaleRun A z l).2 + (addRun A (x::p.dropLast) (scaleRun A z l).1).2 + _
  omega

end Horner

open BitTape.Order.Stream.Convolution (tapes live)

def reduce := Horner.block

theorem reduce_lengths (A : ℕ) (l p : Word) (pos : 0<l.length) :
    (word p).length + l.length + 1 ≤ (reduceRun A l p).2 := by
  induction p with
  | nil =>
    simp only [reduceRun,word_nil,List.length_nil,zero_add]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  | cons x p ih =>
    have le := Horner.step_lengths A l (reduceRun A l p).1
      (by rw [reduce_value];exact reduce_length l p pos) pos x
    simp only [word_cons,List.length_append,record_length,reduceRun]
    omega

theorem reduce_low (A : ℕ) (l p : Word) (pos : 0<l.length) (h : p ≠ []) :
    (word l).length+1 ≤ (reduceRun A l p).2 := by
  cases p with
  | nil => contradiction
  | cons x p =>
    have le := Horner.step_lengths A l (reduceRun A l p).1
      (by rw [reduce_value];exact reduce_length l p pos) pos x
    simp only [reduceRun]
    omega

theorem reduce_exec {P : Block Port} (hp : AddSpec P) (A : ℕ) (l p : Word) (pos : 0<l.length) :
    (reduce P).Exec (Add.bank (word p) (word l) [])
      (Add.bank [] (word l) (word (reduceRun A l p).1))
      (2*(word l).length+11*(reduceRun A l p).2+5) := by
  have start := Shift.turn_exec (word p) [] []
  rw [List.append_nil] at start
  have prep := Convolution.turn.subrun (m:=tapes (word p) (word l) [] [] [] []) (s:=live l [] p) start
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e <;> rfl)
  have iter := Horner.rows hp A l p [] pos (Block.exit _ rfl)
  have run := (prep.seq (Horner.zero_exec l p)).seq iter
  have le := reduce_lengths A l p pos
  apply Block.Exec.mono (Convolution.binding.subrun run (by intro i; cases i <;> rfl)
    (by intro i; cases i <;> rfl) (by intro i e; cases i <;> cases e))
  omega

theorem reduce_paid {P : Block Port} (hp : AddSpec P) (A : ℕ) (l p : Word)
    (pos : 0<l.length) (h : p ≠ []) :
    (reduce P).Paid (Add.bank (word p) (word l) [])
      (Add.bank [] (word l) (word (reduceRun A l p).1))
      (36*(reduceRun A l p).2) := by
  have le := reduce_low A l p pos h
  have run := (reduce_exec hp A l p pos).mono (k:=18*(reduceRun A l p).2) (by omega)
  simpa only [← Nat.mul_assoc] using run.paid

end BitTape.Order.Stream
#print axioms BitTape.Order.Stream.reduce_paid
