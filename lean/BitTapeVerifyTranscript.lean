module

public import BitTapeVerify

@[expose] public section

/-! The raw emit stream is already head-low in reverse chronology.
If it fits, only the high zero padding remains to be supplied. -/
namespace BitTape.Verify
open BitXHeap (Output verify value)

def padded (w : ℕ) (rev : List Bool) : List Bool := rev.take w ++ List.replicate (w-rev.length) false

@[simp] theorem padded_length (w : ℕ) (rev : List Bool) : (padded w rev).length = w := by
  simp [padded]
  omega

private theorem push_pad (p : List Bool) (n : ℕ) (b : Bool) :
    Output.push ⟨p ++ List.replicate (n+1) false,n+1,false⟩ b =
      ⟨(b :: p) ++ List.replicate n false,n,false⟩ := by
  let q := (b :: p) ++ List.replicate n false
  change Output.mk ((b :: (p ++ List.replicate (n+1) false)).take (p ++ List.replicate (n+1) false).length) n false =
    Output.mk q n false
  have total : (p ++ List.replicate (n+1) false).length = q.length := by simp [q]; omega
  have extra : b :: (p ++ List.replicate (n+1) false) = q ++ [false] := by
    simp [q,List.replicate_succ',List.append_assoc]
  rw [total,extra,List.take_left]

private theorem fold_fit (p : List Bool) (n : ℕ) (ys : List Bool) (fit : ys.length ≤ n) :
    ys.foldl Output.push ⟨p ++ List.replicate n false,n,false⟩ =
      ⟨ys.reverse ++ p ++ List.replicate (n-ys.length) false,n-ys.length,false⟩ := by
  induction ys generalizing p n with
  | nil => simp
  | cons b ys ih =>
    cases n with
    | zero => simp at fit
    | succ n =>
      have rest : ys.length ≤ n := by simpa using fit
      rw [List.foldl_cons,push_pad,ih (b :: p) n rest]
      simp [List.reverse_cons,List.append_assoc]

private theorem sticky (ys : List Bool) (o : Output) (h : o.overflow = true) :
    (ys.foldl Output.push o).overflow = true := by
  induction ys generalizing o with
  | nil => exact h
  | cons b ys ih =>
    rw [List.foldl_cons]
    apply ih
    cases e : o.left <;> simp [Output.push,e,h]

private theorem overlong (ys : List Bool) (o : Output) (h : o.left < ys.length) :
    (ys.foldl Output.push o).overflow = true := by
  induction ys generalizing o with
  | nil => simp at h
  | cons b ys ih =>
    rw [List.foldl_cons]
    cases e : o.left with
    | zero => exact sticky ys (o.push b) (by simp [Output.push,e])
    | succ n => apply ih; simp [Output.push,e] at *; omega

def finishValue (x reversedEmits : List Bool) : Option ℕ :=
  (reversedEmits.reverse.foldl Output.push (Output.blank x.length)).finish x

theorem finish_eq (x rev : List Bool) : finishValue x rev =
    if rev.length ≤ x.length then
      if verify x (padded x.length rev) then some (value (padded x.length rev)) else none
    else none := by
  by_cases fit : rev.length ≤ x.length
  · have bound : rev.reverse.length ≤ x.length := by simpa using fit
    have h := fold_fit [] x.length rev.reverse bound
    simp only [List.reverse_reverse,List.length_reverse,List.append_nil,List.nil_append] at h
    simp [finishValue,Output.blank,encode_zero,h,padded,List.take_of_length_le fit,fit,Output.finish]
  · have h := overlong rev.reverse (Output.blank x.length) (by simp [Output.blank]; omega)
    unfold finishValue Output.finish
    rw [h]
    simp [fit]

end BitTape.Verify
#print axioms BitTape.Verify.finish_eq
