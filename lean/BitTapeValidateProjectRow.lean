module

public import BitTapeValidateProjectRule

@[expose] public section

namespace BitTape.Validate.ProjectTape

def position (j : ℕ) : List Cell := List.replicate j .mark

private theorem read_key (key : List Bool) (tail p a b o y : List Cell) :
    Runs rule .header (store (bits key ++ .sep :: tail) p a b o y) .skip
      (store tail p (.sep :: ((bits key).reverse ++ a)) b (.sep :: ((bits key).reverse ++ o)) y)
      (key.length+1) := by
  induction key generalizing a o with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .header (store (.bit c :: (bits cs ++ .sep :: tail)) p a b o y)
        .header (store (bits cs ++ .sep :: tail) p (.bit c :: a) b (.bit c :: o) y) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (.bit c :: a) (.bit c :: o))

private theorem skip_prefix (pre : List Bool) (tail a b o y : List Cell) :
    Runs rule .skip (store (bits pre ++ tail) (position pre.length) a b o y) .skip
      (store tail [] ((bits pre).reverse ++ a) (position pre.length ++ b) o y) pre.length := by
  induction pre generalizing a b with
  | nil => exact .refl _ _
  | cons c cs ih =>
    have one : Runs rule .skip (store (.bit c :: (bits cs ++ tail)) (.mark :: position cs.length) a b o y)
        .skip (store (bits cs ++ tail) (position cs.length) (.bit c :: a) (.mark :: b) o y) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    have endMarks : position (cs.length+1) ++ b = position cs.length ++ .mark :: b := by
      simp [position,List.replicate_succ',List.append_assoc]
    simp only [List.length_cons]
    rw [endMarks]
    simpa [position,bits,List.reverse_cons,List.replicate_succ,List.append_assoc,Nat.add_comm 1] using
      one.trans (ih (.bit c :: a) (.mark :: b))

private theorem consume_suffix (post : List Bool) (tail a b o y : List Cell) :
    Runs rule .suffix (store (bits post ++ .last :: tail) [] a b o y) .restorePos
      (store tail [] (.last :: ((bits post).reverse ++ a)) b (.last :: o) y) (post.length+1) := by
  induction post generalizing a with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .suffix (store (.bit c :: (bits cs ++ .last :: tail)) [] a b o y)
        .suffix (store (bits cs ++ .last :: tail) [] (.bit c :: a) b o y) 1 :=
      Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (.bit c :: a))

private theorem restore_pos (tail p a b o y : List Cell) :
    Runs rule .restorePos (store tail p a b o y) .start (store tail (b.reverse ++ p) a [] o y) (b.length+1) := by
  induction b generalizing p with
  | nil => exact Runs.one rfl (fun i => by cases i <;> rfl)
  | cons c cs ih =>
    have one : Runs rule .restorePos (store tail p a (c :: cs) o y)
        .restorePos (store tail (c :: p) a cs o y) 1 := Runs.one rfl (fun i => by cases i <;> rfl)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: p))

theorem record (w id : ℕ) (pre : List Bool) (bit : Bool) (post : List Bool) (tail a o y : List Cell) :
    Runs rule .start (store (ready w (id,pre ++ bit :: post) ++ tail) (position pre.length) a [] o y)
      .start (store tail (position pre.length) ((ready w (id,pre ++ bit :: post)).reverse ++ a)
        [] ((ready w (id,[bit])).reverse ++ o) y) (w+2*pre.length+post.length+5) := by
  let key := high id w
  let p := position pre.length
  let suffix := bits post ++ .last :: tail
  let payload := bits pre ++ .bit bit :: suffix
  let old := Cell.sep :: ((bits key).reverse ++ .mark :: a)
  let copied := Cell.sep :: ((bits key).reverse ++ .mark :: o)
  have h₀ : Runs rule .start (store (.mark :: (bits key ++ .sep :: payload)) p a [] o y)
      .header (store (bits key ++ .sep :: payload) p (.mark :: a) [] (.mark :: o) y) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  have h₁ := read_key key payload p (.mark :: a) [] (.mark :: o) y
  have h₂ := skip_prefix pre (.bit bit :: suffix) old [] copied y
  rw [List.append_nil] at h₂
  have h₃ : Runs rule .skip (store (.bit bit :: suffix) [] ((bits pre).reverse ++ old) p copied y)
      .suffix (store suffix [] (.bit bit :: ((bits pre).reverse ++ old)) p (.bit bit :: copied) y) 1 :=
    Runs.one rfl (fun i => by cases i <;> rfl)
  have h₄ := consume_suffix post tail (.bit bit :: ((bits pre).reverse ++ old)) p (.bit bit :: copied) y
  have h₅ := restore_pos tail [] (.last :: ((bits post).reverse ++ .bit bit :: ((bits pre).reverse ++ old)))
    p (.last :: .bit bit :: copied) y
  have pReverse : p.reverse = p := by simp [p,position]
  rw [List.append_nil,pReverse] at h₅
  have all := ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅
  have layout : .mark :: (bits key ++ .sep :: payload) = ready w (id,pre ++ bit :: post) ++ tail := by
    simp [key,payload,suffix,ready,stage,pack,BitTape.digits,bits,List.append_assoc]
  have back : .last :: ((bits post).reverse ++ .bit bit :: ((bits pre).reverse ++ old)) =
      (ready w (id,pre ++ bit :: post)).reverse ++ a := by
    simp [old,key,ready,stage,pack,BitTape.digits,bits,List.reverse_append,List.append_assoc]
  have out : .last :: .bit bit :: copied = (ready w (id,[bit])).reverse ++ o := by
    simp [copied,key,ready,stage,pack,BitTape.digits,bits,List.reverse_append,List.append_assoc]
  rw [show Cell.mark :: (bits key ++ .sep :: payload) = _ from layout,back,out] at all
  exact all.mono (by simp [key,high,low,p,position]; omega)

end BitTape.Validate.ProjectTape
