module

public import BitTapeDegreeCore
public import Mathlib.Data.List.Induction

@[expose] public section

namespace BitTape.Degree
open SparseRecoveryCodec (Code PolyTape degree? isZeroCode)
open SparseRecoveryEuclid (trim)
open SparseBitField (isZero ofBlock)
open BitTape.Field (word poly)
open Sparse (encode)
variable {k d : ℕ}

theorem degree_lt {a : PolyTape k} (ok : degree? a = some d) : d < a.length := by
  induction a generalizing d with
  | nil => contradiction
  | cons x xs ih =>
    rw [degree?] at ok
    cases h : degree? xs with
    | none =>
      rw [h] at ok
      cases e : isZeroCode x <;> simp [e] at ok
      simp [← ok]
    | some i =>
      have lt := ih h
      rw [h] at ok
      simp at ok
      simp [← ok,lt]

theorem length_trim {a : PolyTape k} (ok : degree? a = some d) :
    (trim a).length = d+1 := by
  simp only [trim,ok,List.length_take]
  exact min_eq_left (degree_lt ok)

theorem peak_eq {a : PolyTape k} (ok : degree? a = some d) :
    peak a = word (a.getD d 0) := by
  have h : (trim a).isEmpty = false := by
    have l := length_trim ok
    cases e : trim a with
    | nil => simp [e] at l
    | cons => rfl
  rw [peak,h,ite_eq_right (by decide),length_trim ok]
  simp [trim,ok,List.getD]

theorem degree_snoc (a : PolyTape k) (x : Code k) :
    degree? (a++[x]) = if isZeroCode x then degree? a else some a.length := by
  induction a with
  | nil => simp [degree?]
  | cons y a ih =>
    rw [List.cons_append,degree?,ih]
    cases isZeroCode x <;> simp [degree?]

theorem trim_snoc (a : PolyTape k) (x : Code k) :
    trim (a++[x]) = if isZeroCode x then trim a else a++[x] := by
  rw [trim,degree_snoc]
  cases e : isZeroCode x with
  | false => simp
  | true =>
    simp only [ite_true,trim]
    cases h : degree? a with
    | none => rfl
    | some d =>
      have ht : d+1 ≤ a.length := degree_lt h
      simp only
      calc
        _ = ((a++[x]).take a.length).take (d+1) := by
          rw [List.take_take]; simp [ht]
        _ = _ := by rw [List.take_left]

theorem peak_snoc (a : PolyTape k) (x : Code k) (h : isZeroCode x = false) :
    peak (a++[x]) = word x := by
  rw [peak_eq (d:=a.length) (by rw [degree_snoc,h]; rfl)]
  simp [List.getD]

theorem encode_zero (x : Code k) : (encode x).all (fun b => !b) = isZeroCode x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold encode isZeroCode ofBlock
    rw [List.ofFn_succ,List.ofFn_succ (f:=x),List.all_cons,isZero]
    have h := ih (fun i => x i.succ)
    unfold encode isZeroCode ofBlock at h
    rw [h]
    simp

end BitTape.Degree
#print axioms BitTape.Degree.length_trim
#print axioms BitTape.Degree.peak_eq
