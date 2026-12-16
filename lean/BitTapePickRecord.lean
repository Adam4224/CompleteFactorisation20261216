module

public import BitTapeScaleRunDot
public import BitTapePickCore

@[expose] public section

namespace BitTape.Pick
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 16384
variable {X : Type}

namespace Filter

def keep (b : Bool) (x r : L) := if b then x.reverse++r else r

theorem keep_len (b : Bool) (x r : L) : (keep b x r).length ≤ x.length+r.length := by
  cases b <;> simp [keep]

theorem header_bits (b : Bool) (z : List Bool) (a m s r i : L) :
    Runs rule (.tag b) (bank a (maskRow z++m) [] [] s r i)
      (.body b) (bank a m [] [] ((maskRow z).reverse++s) r (keep b (pack z [] []) i))
      (z.length+3) := by
  induction z generalizing s i with
  | nil =>
    have h : Runs rule (.tag b) (bank a (.last::m) [] [] s r i)
        (.sep b) (bank a m [] [] (.last::s) r (keep b [.mark] i)) 1 := by
      cases b <;> exact .one rfl (by intro j;cases j <;> rfl)
    have g : Runs rule (.sep b) (bank a m [] [] (.last::s) r (keep b [.mark] i))
        (.finish b) (bank a m [] [] (.last::s) r (keep b [.mark,.sep] i)) 1 := by
      cases b <;> exact .one rfl (by intro j;cases j <;> rfl)
    have t : Runs rule (.finish b) (bank a m [] [] (.last::s) r (keep b [.mark,.sep] i))
        (.body b) (bank a m [] [] (.last::s) r (keep b [.mark,.sep,.last] i)) 1 := by
      cases b <;> exact .one rfl (by intro j;cases j <;> rfl)
    exact (h.trans g).trans t
  | cons d z ih =>
    have h := ih (.bit d::s) (keep b [.bit d] i)
    cases b <;>
      simp only [ScaleRun.mask_cons,List.cons_append,List.reverse_cons,List.append_assoc,
        List.length_cons,pack,bits,List.map_cons,keep,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
      exact ((Runs.one rfl (by intro j;cases j <;> rfl)).trans h).mono (by omega)

theorem tag (b : Bool) (W : ℕ) (id : Option ℕ) (a m s r i : L) :
    Runs rule (.tag b) (bank a (header W id++m) [] [] s r i)
      (.body b) (bank a m [] [] ((header W id).reverse++s) r (keep b (emit W id) i))
      ((header W id).length+2) := by
  cases id with
  | none =>
    cases b <;> exact (Runs.one rfl (by intro j;cases j <;> rfl)).mono (by omega)
  | some j =>
    exact (header_bits b (low j W) a m s r i).mono (by simp [header,maskRow,bits])

theorem body (b : Bool) (z : List Bool) (a m s r i : L) :
    Runs rule (.body b) (bank a (maskRow z++m) [] [] s r i)
      .test (bank a m [] [] ((maskRow z).reverse++s) (keep b (maskRow z) r) i)
      (maskRow z).length := by
  induction z generalizing s r with
  | nil => cases b <;> exact .one rfl (by intro j;cases j <;> rfl)
  | cons d z ih =>
    have h := ih (.bit d::s) (keep b [.bit d] r)
    cases b <;>
      simp only [ScaleRun.mask_cons,List.cons_append,List.reverse_cons,List.append_assoc,
        List.length_cons,keep,ite_true,Bool.false_eq_true,ite_false] at h ⊢ <;>
      exact ((Runs.one rfl (by intro j;cases j <;> rfl)).trans h).mono (by omega)

theorem one (b : Bool) (W : ℕ) (id : Option ℕ) (z : List Bool) (a m s r i : L) :
    Runs rule .test (bank (.bit b::.last::a) (record W id z++m) [] [] s r i)
      .test (bank a m [] [] ((record W id z).reverse++s) (keep b (maskRow z) r) (keep b (emit W id) i))
      ((record W id z).length+4) := by
  have h : Runs rule .test (bank (.bit b::.last::a) (record W id z++m) [] [] s r i)
      (.last b) (bank (.last::a) (record W id z++m) [] [] s r i) 1 := by
    cases e : record W id z++m with
    | nil => simp [record,maskRow] at e
    | cons => exact .one rfl (by intro j;cases j <;> rfl)
  have g : Runs rule (.last b) (bank (.last::a) (record W id z++m) [] [] s r i)
      (.tag b) (bank a (record W id z++m) [] [] s r i) 1 :=
    .one rfl (by intro j;cases j <;> rfl)
  have t := tag b W id a (maskRow z++m) s r i
  have p := body b z a m ((header W id).reverse++s) r (keep b (emit W id) i)
  simp only [record,List.append_assoc,List.reverse_append,List.length_append] at g ⊢
  simp only [record,List.append_assoc] at h
  exact (((h.trans g).trans t).trans p).mono (by omega)

end Filter
end BitTape.Pick
#print axioms BitTape.Pick.Filter.one
