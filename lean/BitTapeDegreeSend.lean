module

public import BitTapeDegreeScan

@[expose] public section

namespace BitTape.Degree
open SparseRecoveryCodec (Code PolyTape)
open BitTape.Field (word poly)
open Sparse (encode)
set_option maxHeartbeats 2700000
set_option maxRecDepth 9000

theorem rewind (b : List Bool) (s c t : L) :
    Run .rewind (bank (bits b ++ .last::s) [] [] c t)
      .send (bank s [] [] c (.last :: ((bits b).reverse ++ t))) (b.length+1) := by
  induction b generalizing t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x b ih =>
    have h : Run .rewind (bank (bits (x::b) ++ .last::s) [] [] c t)
        .rewind (bank (bits b ++ .last::s) [] [] c (.bit x::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.one_add] using h.trans (ih _)

theorem send_bits (xs : List Bool) (s n b c t : L) :
    Run .send (bank s n b c (bits xs ++ t)) .send
      (bank ((bits xs).reverse ++ s) n ((bits xs).reverse ++ b) c t) xs.length := by
  induction xs generalizing s b with
  | nil => exact Runs.refl _ _
  | cons x xs ih =>
    have h : Run .send (bank s n b c (bits (x::xs) ++ t))
        .send (bank (.bit x::s) n (.bit x::b) c (bits xs ++ t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.one_add] using h.trans (ih _ _)

variable {k : ℕ}

theorem send_word (x : Code k) (s n b c t : L) :
    Run .send (bank s n b c ((word x).reverse ++ t)) .send
      (bank (word x ++ s) (.mark::n) (word x ++ b) c t) (word x).length := by
  have h : Run .send (bank s n b c ((word x).reverse ++ t))
      .send (bank (.last::s) (.mark::n) (.last::b) c (bits (encode x).reverse ++ t)) 1 := by
    simp only [word,ScaleRun.maskRow,List.reverse_append,List.reverse_singleton,
      List.singleton_append,bits,List.map_reverse]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  simpa [word,ScaleRun.maskRow,bits,Nat.one_add] using h.trans (send_bits _ _ _ _ _ _)

theorem send (a : PolyTape k) (s n b c : L) :
    Run .send (bank s n b c (poly a).reverse) done
      (bank (poly a ++ s) (List.replicate a.length .mark ++ n) (poly a ++ b) c [])
      ((poly a).length + 1) := by
  induction a using List.reverseRecOn generalizing s n b with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | append_singleton a x ih =>
    have e : poly (a++[x]) = poly a ++ word x := by simp [poly]
    rw [e,List.reverse_append,List.length_append,List.length_append,
      List.length_singleton,List.replicate_succ']
    simpa only [List.append_assoc,List.singleton_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using (send_word x s n b c (poly a).reverse).trans (ih _ _ _)

end BitTape.Degree
#print axioms BitTape.Degree.send
