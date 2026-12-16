module

public import BitTapeEuclidInitCore

@[expose] public section

namespace BitTape.Euclid.Init
open BitTape.Sparse (encode)
open BitTape.Field (word poly)
open SparseRecoveryCodec (Code PolyTape oneCode)
open BitTape.ScaleRun (maskRow)
open BitTape.Degree (tally)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

theorem units (d : Bool) (xs : List Bool) (s : L) :
    let input := maskRow (d::xs) ++ s
    let one := .bit true::(zeros xs.length ++ [.last])
    Run .start (bank input [] [] [] [] []) (.ready false)
      (bank input one [] one [] []) (2*xs.length+5) := by
  intro input one
  have h : Run .start (bank input [] [] [] [] [])
      .first (bank input [.last] [] [.last] [] []) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  have e : input = .bit d :: (bits xs ++ .last::s) := by simp [input,maskRow,bits]
  have g : Run .first (bank input [.last] [] [.last] [] [])
      .scan (bank (bits xs ++ .last::s) [.last] [] [.last] [] [.bit d]) 1 := by
    rw [e]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  have t := ((h.trans g).trans (scan _ _ _ _)).trans (restore _ _ _)
  simp only [List.reverse_append,List.reverse_singleton,List.reverse_reverse,
    List.length_append,List.length_reverse,List.singleton_append,List.length_singleton] at t
  rw [e] at t ⊢
  apply t.mono
  simp [bits]; omega

theorem read (p : Bool) (xs : List Bool) (s x y b m t : L) :
    Run (.read p) (bank (maskRow xs ++ s) x y b m t)
      (.push (!p)) (bank s (zeros xs.length ++ x) y b (if p then .mark::m else m)
        ((maskRow xs).reverse ++ t)) (xs.length+1) := by
  induction xs generalizing x t with
  | nil => cases p <;> exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons d xs ih =>
    have h : Run (.read p) (bank (maskRow (d::xs) ++ s) x y b m t)
        (.read p) (bank (maskRow xs ++ s) (.bit false::x) y b m (.bit d::t)) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [show maskRow (d::xs) = .bit d::maskRow xs from rfl] at h ⊢
    simpa only [List.length_cons,zero_succ,List.reverse_cons,List.append_assoc,
      List.singleton_append,Nat.one_add] using h.trans (ih _ _)

theorem push (p : Bool) (s x y b m t : L) :
    Run (.push p) (bank s x y b m t)
      (.ready p) (bank s x (t.reverse ++ y) b m []) (t.length+1) := by
  induction t generalizing y with
  | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
  | cons c t ih =>
    have h : Run (.push p) (bank s x y b m (c::t))
        (.push p) (bank s x (c::y) b m t) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
      Nat.one_add] using h.trans (ih _)

variable {k : ℕ}
theorem take_one (p : Bool) (v : Code k) (s x y b m : L) :
    Run (.ready p) (bank (word v ++ s) x y b m [])
      (.ready (!p)) (bank s (word (0 : Code k) ++ x) (word v ++ y) b
        (if p then .mark::m else m) []) (2*k+4) := by
  have h : Run (.ready p) (bank (word v ++ s) x y b m [])
      (.read p) (bank (word v ++ s) (.last::x) y b m []) 1 := by
    unfold word maskRow
    cases encode v with
    | nil => exact Runs.one rfl (by intro i; cases i <;> rfl)
    | cons d xs => exact Runs.one rfl (by intro i; cases i <;> rfl)
  have r := read p (encode v) s (.last::x) y b m []
  rw [List.append_nil] at r
  have a := (h.trans r).trans (push _ _ _ _ _ _ _)
  rw [List.reverse_reverse,List.length_reverse,Sparse.length_encode] at a
  have z : word (0 : Code k) ++ x = zeros k ++ .last::x := by
    simp [word,maskRow,zeros]
  rw [z]
  apply a.mono
  rw [←show word v=maskRow (encode v) from rfl,Field.word_length]
  omega

end BitTape.Euclid.Init
#print axioms BitTape.Euclid.Init.take_one
