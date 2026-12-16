module

public import BitTapeZeroRule

@[expose] public section

namespace BitTape.Zero

private theorem bump_length (c : Bool) (bs : List Bool) : (bump c bs).length = bs.length := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih => simp [bump, ih]

private theorem scan_key (carry : Bool) (a p s o : List Cell) (bs : List Bool) :
    Runs rule (.key carry) (store a (bits bs) p s o) .restoreKey
      (store a [] p ((bits (bump carry bs)).reverse ++ s) (.mark :: ((bits bs).reverse ++ o)))
      (bs.length+1) := by
  induction bs generalizing carry s o with
  | nil => exact Control.key_empty
  | cons b bs ih =>
    have one := Control.key_cell (carry:=carry) (a:=a) (n:=bits bs) (p:=p) (s:=s) (o:=o) (b:=b)
    simpa [bump,bits,List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using
      one.trans (ih (b && carry) (.bit (b != carry) :: s) (.bit b :: o))

private theorem restore_key (a n p o s : List Cell) :
    Runs rule .restoreKey (store a n p s o) .payload
      (store a (s.reverse ++ n) p [] (.sep :: o)) (s.length+1) := by
  induction s generalizing n with
  | nil => exact Control.restore_key_empty
  | cons c cs ih =>
    have one := Control.restore_key_cell (a:=a) (n:=n) (p:=p) (s:=cs) (o:=o) (c:=c)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: n))

private theorem scan_payload (a n s o p : List Cell) :
    Runs rule .payload (store a n p s o) .restorePayload
      (store a n [] (p.reverse ++ s) (.last :: (p.reverse ++ o))) (p.length+1) := by
  induction p generalizing s o with
  | nil => exact Control.payload_empty
  | cons c cs ih =>
    have one := Control.payload_cell (a:=a) (n:=n) (p:=cs) (s:=s) (o:=o) (c:=c)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: s) (c :: o))

private theorem restore_payload (a n p o s : List Cell) :
    Runs rule .restorePayload (store a n p s o) .start
      (store a n (s.reverse ++ p) [] o) (s.length+1) := by
  induction s generalizing p with
  | nil => exact Control.restore_payload_empty
  | cons c cs ih =>
    have one := Control.restore_payload_cell (a:=a) (n:=n) (p:=p) (s:=cs) (o:=o) (c:=c)
    simpa [List.reverse_cons,List.append_assoc,Nat.add_left_comm 1] using one.trans (ih (c :: p))

theorem record (c : Cell) (a o : List Cell) (key data : List Bool) :
    Runs rule .start (store (c :: a) (bits key) (bits data) [] o)
      .start (store a (bits (bump true key)) (bits data) [] ((pack key [] data).reverse ++ o))
      (2*key.length+2*data.length+5) := by
  let k' := bits (bump true key)
  let afterKey := Cell.mark :: ((bits key).reverse ++ o)
  let afterPayload := Cell.last :: ((bits data).reverse ++ .sep :: afterKey)
  have h₀ := Control.start_cell (c:=c) (a:=a) (n:=bits key) (p:=bits data) (s:=[]) (o:=o)
  have h₁ := scan_key true a (bits data) [] o key
  have h₂ := restore_key a [] (bits data) afterKey k'.reverse
  have h₃ := scan_payload a k' [] (.sep :: afterKey) (bits data)
  have h₄ := restore_payload a k' [] afterPayload (bits data).reverse
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h₁ h₂ h₃ h₄
  have steps := (((h₀.trans h₁).trans h₂).trans h₃).trans h₄
  have shape : afterPayload = (pack key [] data).reverse ++ o := by
    simp [afterPayload, afterKey, pack, bits, List.reverse_append,List.append_assoc]
  rw [shape] at steps
  exact steps.mono (by simp [k', bits, bump_length]; omega)

end BitTape.Zero
