module

public import BitTapeRationalPolarity

@[expose] public section

/-! Prefix and suffix work are bounded by the number of cells in
the current row. A right fold on reversed records reproduces even
the original tie order of combineRun. -/
namespace BitTape.Rational
open BitTape.Reduce (Stack L bank setup both idle row recBody output_eq row_size no_last header header_size row_form)
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 700000
open LiteralPublicRational (Entry code combine sorted grouped)
open FifthSignedSourceWord (RationalKey)
open BitPublicRationalReserve (exponentMass exponent_member exponent_cons combine_mass combine_length)
open BitPublicBackendClock (keyWidths)
variable {w d N : ℕ} {a b : Entry} {xs : List Entry}

variable (aux : RationalKey → List Bool)
def word (d : ℕ) (x : Entry) : Row := (code x.1,data (aux x.1) d x.2.natAbs)
def rows (d : ℕ) (xs : List Entry) := xs.map (word aux d)

theorem one_row (ok : code a.1<2^w ∧ Proper a ∧ a.2.natAbs<2^d) (t : Fit w d (combine xs)) (y : L) :
    Run .fold (bank (output w (rows aux d (combine xs))) (row w (word aux d a) ++ y) [] []) .fold
      (bank (output w (rows aux d (combine (a::xs)))) y [] []) (4*((row w (word aux d a)).length+1)) := by
  rw [combine]
  cases e : combine xs with
  | nil =>
    let u := word aux d a
    have first : Run .fold (bank [] (row w u ++ y) [] []) .more (bank [] (row w u ++ y) [] []) 1 :=
      Runs.one rfl (by intro i; cases i <;> rfl)
    rw [row,List.append_assoc,List.singleton_append] at first
    have h := first.trans (unequal _ [] y [] [] (no_last w u))
    simp only [u,rows,List.map_cons,List.map_nil,output_eq,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,row,List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append,
      List.length_nil] at h ⊢
    exact h.mono (by simp only [List.length_append,List.length_singleton]; omega)
  | cons b bs =>
    rw [e] at t
    dsimp only
    let x := output w (rows aux d bs)
    have h := start_pair (word aux d a) (word aux d b) w x y ok.1 t.head.1
    by_cases eq : code a.1=code b.1
    · have sameKey := RetainedColumnCodes.rational_injective eq
      have mag := (magnitude ok.2.1 t.head.2.1 sameKey).1
      rw [ite_eq_left eq]
      simp only [word,←sameKey,ite_true] at h
      have r := h.trans (same (aux a.1) ok.2.2 t.head.2.2 x y _ _)
      rw [List.reverse_reverse,List.append_assoc] at r
      simp only [x,rows,List.map_cons,output_eq,List.flatMap_cons,word,←sameKey,mag,row_form] at r ⊢
      apply r.mono
      simp only [List.length_reverse,header_size,row_size]
      omega
    · simp only [word,eq,ite_false] at h
      rw [ite_eq_right eq]
      have r := h.trans (unequal (bits (word aux d a).2) (bits (word aux d b).2++ .last::x) y _ _ (by simp [bits]))
      rw [List.reverse_reverse,List.reverse_reverse,List.append_assoc] at r
      simp only [x,rows,List.map_cons,output_eq,List.flatMap_cons,word,row_form] at r ⊢
      apply r.mono
      simp only [List.length_reverse,header_size,row_size,bits,List.length_map]
      omega

theorem fold (h : Fit w d xs) (y : L) :
    Run .fold (bank [] (output w (rows aux d xs).reverse ++ y) [] []) .fold
      (bank (output w (rows aux d (combine xs))) y [] [])
        (4*((output w (rows aux d xs)).length+xs.length)) := by
  induction xs generalizing y with
  | nil => exact Runs.refl _ _
  | cons a xs ih =>
    have g := (ih h.tail (row w (word aux d a) ++ y)).trans (one_row aux h.head h.tail.combined y)
    simp only [rows,List.map_cons,output_eq,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc,List.length_append,List.length_cons] at g ⊢
    exact g.mono (by omega)

def price (w d : ℕ) (xs : List Entry) := 6*(output w (rows aux d xs)).length+5*xs.length+2

theorem run (h : Fit w d xs) :
    Run .start (setup (output w (rows aux d xs))) .done (setup (output w (rows aux d (combine xs))))
      (price aux w d xs) := by
  have a := (reverse_all w (rows aux d xs) []).trans (fold aux h [])
  have stop : Run .fold (setup (output w (rows aux d (combine xs)))) .done
      (setup (output w (rows aux d (combine xs)))) 1 :=
    Runs.one rfl (by intro i; cases i <;> rfl)
  apply (a.trans stop).mono
  unfold price
  rw [show (rows aux d xs).length=xs.length from List.length_map _]
  omega

end BitTape.Rational
#print axioms BitTape.Rational.run
