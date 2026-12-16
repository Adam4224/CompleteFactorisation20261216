module

public import BitTapeDegreeFacts

@[expose] public section

namespace BitTape.Degree
open SparseRecoveryCodec (Code PolyTape isZeroCode)
open BitTape.Field (word poly)
open Sparse (encode)
set_option maxHeartbeats 2700000
set_option maxRecDepth 9000

theorem reverse (a t : L) : Run start (bank a [] [] [] t)
    .fetch (bank [] [] [] [] (a.reverse ++ t)) (a.length+1) := by
  induction a generalizing t with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c a ih =>
    have h : Run start (bank (c::a) [] [] [] t) start (bank a [] [] [] (c::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.one_add] using h.trans (ih (c::t))

theorem drop (a c t : L) :
    Run .drop (bank a [] [] c t) .fetch (bank a [] [] [] t) (c.length+1) := by
  induction c with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x c ih =>
    have h : Run .drop (bank a [] [] (x::c) t) .drop (bank a [] [] c t) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,Nat.one_add] using h.trans ih

def Next (z : Bool) : PC := if z then .drop else .rewind

theorem scan (xs : List Bool) (a c t : L) (boundary : t=[] ∨ ∃ u,t=.last::u) (z : Bool) :
    Run (.scan z) (bank a [] [] c (bits xs ++ t)) (Next (z && xs.all (fun b => !b)))
      (bank ((bits xs).reverse ++ a) [] [] ((bits xs).reverse ++ c) t) (xs.length+1) := by
  induction xs generalizing a c z with
  | nil =>
    rcases boundary with rfl|⟨u,rfl⟩ <;> cases z <;>
      exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons x xs ih =>
    have h : Run (.scan z) (bank a [] [] c (bits (x::xs) ++ t)) (.scan (z && !x))
        (bank (.bit x::a) [] [] (.bit x::c) (bits xs ++ t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [bits,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.length_cons,Nat.one_add,List.all_cons,Bool.and_assoc] using h.trans (ih _ _ _)

variable {k : ℕ}

theorem boundary (a : PolyTape k) : (poly a).reverse=[] ∨ ∃ t,(poly a).reverse=.last::t := by
  induction a using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton a x _ =>
    right
    simp [poly,word,ScaleRun.maskRow]

theorem fetch (x : Code k) (a : PolyTape k) (s : L) :
    Run .fetch (bank s [] [] [] ((word x).reverse ++ (poly a).reverse))
      (Next (isZeroCode x)) (bank (word x ++ s) [] [] (word x) (poly a).reverse)
      (k+2) := by
  have h : Run .fetch (bank s [] [] [] ((word x).reverse ++ (poly a).reverse))
      (.scan true) (bank (.last::s) [] [] [.last] (bits (encode x).reverse ++ (poly a).reverse)) 1 := by
    simp only [word,ScaleRun.maskRow,List.reverse_append,List.reverse_singleton,
      List.singleton_append,bits,List.map_reverse]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  have r := h.trans (scan _ _ _ _ (boundary a) _)
  simpa [bits,List.all_reverse,encode_zero,word,ScaleRun.maskRow,Nat.one_add] using r

end BitTape.Degree
#print axioms BitTape.Degree.fetch
