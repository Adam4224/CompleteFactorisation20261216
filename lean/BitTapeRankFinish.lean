module

public import BitTapeRankCore
public import BitTapeModUpdate

@[expose] public section

/-! Close the last group, strip the high zero prefix of the count
and restore forward order on the two output streams. -/
namespace BitTape.Rank
open BitTape.Zero (bump bump_low)
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000

theorem finish (x : List Bool) (p t d a : L) (i : Bool) :
    Runs rule (.finish i) (mem [] p (bits x) t d a) .strip
      (mem [] p [] ((bits (bump i x)).reverse++t) d a) (x.length+1) := by
  induction x generalizing i t with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    let v := Cell.bit (b != i)
    have h : Runs rule (.finish i) (mem [] p (bits (b::x)) t d a) (.finish (b && i))
        (mem [] p (bits x) (v::t) d a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [bits,bump,v,Nat.one_add] using h.trans (ih _ _)

theorem strip (x : List Bool) (p d a : L) :
    Runs rule .strip (mem [] p [] (bits x) d a) .send
      (mem [] p [] (bits (Rect.stripHigh x)) d a) (x.length+1) := by
  induction x with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b x ih =>
    cases b with
    | false =>
      have h : Runs rule .strip (mem [] p [] (bits (false::x)) d a) .strip
          (mem [] p [] (bits x) d a) 1 := .one rfl (by intro j;cases j <;> rfl)
      simpa [Rect.stripHigh,Nat.one_add] using h.trans ih
    | true => exact (Runs.one rfl (by intro j;cases j <;> rfl)).mono (by simp)

theorem send (t p c d a : L) :
    Runs rule .send (mem [] p c t d a) .clear
      (mem [] p (t.reverse++c) [] d a) (t.length+1) := by
  induction t generalizing c with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b t ih =>
    have h : Runs rule .send (mem [] p c (b::t) d a) .send
        (mem [] p (b::c) t d a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans (ih _)

theorem clear (p c d a : L) :
    Runs rule .clear (mem [] p c [] d a) .returnRows (mem [] [] c [] d a) (p.length+1) := by
  induction p with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b p ih =>
    have h : Runs rule .clear (mem [] (b::p) c [] d a) .clear
        (mem [] p c [] d a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans ih

theorem rewind (d s c a : L) :
    Runs rule .returnRows (mem s [] c [] d a) .returnKeys
      (mem (d.reverse++s) [] c [] [] a) (d.length+1) := by
  induction d generalizing s with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b d ih =>
    have h : Runs rule .returnRows (mem s [] c [] (b::d) a) .returnRows
        (mem (b::s) [] c [] d a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans (ih _)

theorem keys (a p s c : L) :
    Runs rule .returnKeys (mem s p c [] [] a) .done
      (mem s (a.reverse++p) c [] [] []) (a.length+1) := by
  induction a generalizing p with
  | nil => exact .one rfl (by intro j;cases j <;> rfl)
  | cons b a ih =>
    have h : Runs rule .returnKeys (mem s p c [] [] (b::a)) .returnKeys
        (mem s (b::p) c [] [] a) 1 := .one rfl (by intro j;cases j <;> rfl)
    simpa [Nat.one_add] using h.trans (ih _)

open BitXHeap (value encode value_encode)
theorem stripLen (x : List Bool) : (Rect.stripHigh x).length ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons b x ih => cases b <;> simp [Rect.stripHigh]; omega

theorem ended (p d a : L) (w n : ℕ) (seen : Bool)
    (fit : n+seen.toNat<2^w) :
    Runs rule (.start seen) (mem [] p (bits (low n w)) [] d.reverse a.reverse) .done
      (mem d a (bits (encode (n+seen.toNat).size (n+seen.toNat))) [] [] [])
      (3*w+p.length+d.length+a.length+7) := by
  have f : Runs rule (.start seen) (mem [] p (bits (low n w)) [] d.reverse a.reverse)
      (.finish seen) (mem [] p (bits (low n w)) [] d.reverse a.reverse) 1 :=
    .one rfl (by intro j;cases j <;> rfl)
  have j := f.trans (finish _ _ _ _ _ _)
  rw [bump_low,List.append_nil,rev_bits] at j
  have u := (j.trans (strip _ _ _ _)).trans (send _ _ _ _ _)
  have z := (((u.trans (clear _ _ _ _)).trans (rewind _ _ _ _)).trans (keys _ _ _ _))
  rw [List.reverse_reverse,List.reverse_reverse,List.append_nil,List.append_nil,List.append_nil,
    rev_bits,← Rect.trim,Rect.trim_eq,show value (low (n+seen.toNat) w) = n+seen.toNat by rw [Mod.Update.low_eq,value_encode fit]] at z
  apply z.mono
  have := stripLen (low (n+seen.toNat) w).reverse
  simp only [len_bits,List.length_reverse,low,digits_length] at this ⊢
  omega

end BitTape.Rank
#print axioms BitTape.Rank.ended
