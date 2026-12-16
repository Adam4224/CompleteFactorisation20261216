module

public import BitTapeDFSRule

@[expose] public section

namespace BitTape.DFS
open BitTape.Compact (bin bin_len)
open BitXHeap (Word encode)
set_option maxHeartbeats 1200000

theorem save (s x p : L) :
    Run .save (st s x [] [] p [] []) .rewind
      (st [] (s.reverse++x) [] [] (s.reverse++p) [] []) (s.length+1) := by
  induction s generalizing x p with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c s ih =>
    have h : Run .save (st (c::s) x [] [] p [] []) .save
        (st s (c::x) [] [] (c::p) [] []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (c::x) (c::p))).mono (by omega)

theorem rewind (s x p : L) :
    Run .rewind (st s x [] [] p [] []) .done (idle (x.reverse++s) p []) (x.length+1) := by
  induction x generalizing s with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c x ih =>
    have h : Run .rewind (st s (c::x) [] [] p [] []) .rewind (st (c::s) x [] [] p [] []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (c::s))).mono (by omega)

theorem first (n : ℕ) :
    (action .first).Exec (idle (bin n) [] []) (idle (bin n) (record n) []) (2*n.size+3) := by
  have a : Run .first (idle (bin n) [] []) .save (st (bin n) [] [] [] [.last] [] []) 1 :=
    .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  have b := save (bin n) [] [.last]
  have c := rewind [] (bin n).reverse (record n)
  rw [List.append_nil,bin_len] at b
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,bin_len] at c
  exact act (((a.trans b).trans c).mono (by omega))

theorem pop (s p r x : L) (u : Word) :
    Run .pop (st s x [] [] (bits u++(.last::p)) r []) .done
      (st s ((bits u).reverse++x) [] [] p r []) (u.length+1) := by
  induction u generalizing x with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons b u ih =>
    have h : Run .pop (st s x [] [] (bits (b::u)++(.last::p)) r []) .pop
        (st s (.bit b::x) [] [] (bits u++(.last::p)) r []) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    simp only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons]
    exact (h.trans (ih (.bit b::x))).mono (by omega)

theorem popRecord (s p r : L) (n : ℕ) :
    (action .pop).Exec (idle s (record n++p) r) (call s p r n) (n.size+1) := by
  have a := pop s p r [] (encode n.size n).reverse
  simp only [bits,List.map_reverse,List.reverse_reverse,List.append_nil,
    List.length_reverse,BitXHeap.encode_length] at a
  rw [record,List.append_assoc,List.singleton_append]
  exact act a

theorem drain (s r o : L) :
    Run .drain (st s [] [] [] [] r o) .done (st s [] [] [] [] [] (r.reverse++o)) (r.length+1) := by
  induction r generalizing o with
  | nil => exact .one rfl (by rintro (i|i) <;> cases i <;> rfl)
  | cons c r ih =>
    have h : Run .drain (st s [] [] [] [] (c::r) o) .drain (st s [] [] [] [] r (c::o)) 1 :=
      .one rfl (by rintro (i|i) <;> cases i <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact (h.trans (ih (c::o))).mono (by omega)

theorem finish_exec (s y : L) :
    (action .drain).Exec (idle s [] y.reverse) (st s [] [] [] [] [] y) (y.length+1) := by
  have e := drain s y.reverse []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at e
  exact act e

end BitTape.DFS
#print axioms BitTape.DFS.popRecord
