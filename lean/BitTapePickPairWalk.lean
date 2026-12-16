module

public import BitTapePickPairs

@[expose] public section

namespace BitTape.Pick.Pairing
open ScaleRun (maskRow)
open Tickets (plain plain_cons plain_len)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 13000
variable {X : Type}

open Scalar (num)

theorem base (a w : ℕ) (s z : L) :
    Runs rule .copy (bank s (num w a) z []) (.take false)
      (bank s (num w a) ((maskRow (low a w)).reverse++z) []) (2*w+2) := by
  have h := copy s (num w a) z []
  rw [List.append_nil] at h
  have k := back s [] (.last::((num w a).reverse++z)) (num w a).reverse
  rw [List.reverse_reverse,List.append_nil] at k
  rw [show (maskRow (low a w)).reverse++z=.last::((num w a).reverse++z) by
    simp [maskRow,List.reverse_append,num]]
  exact (h.trans k).mono (by simp [num,bits,low];omega)

theorem stop (b : Bool) (a z : L) :
    Runs rule (.take b) (bank [] a z []) .rewind (bank [] a z []) 1 :=
  .one rfl (by intro i;cases i <;> rfl)

theorem first (b : Bool) (w i : ℕ) (xs : List ℕ) (a z : L) :
    Runs rule (.take b) (bank (plain w (i::xs)) a z []) (next b)
      (bank (plain w xs) a ((maskRow (low i w)).reverse++z) []) (w+1) := by
  have h := take b (low i w) (plain w xs) a z
  rwa [show (low i w).length=w by simp [low]] at h

theorem walk (a w : ℕ) : ∀ (xs : List ℕ) (z : L),
    Runs rule (.take false) (bank (plain w xs) (num w a) z []) .rewind
      (bank [] (num w a) ((plain w (insert a xs)).reverse++z) [])
      (xs.length*(2*w+2)+1)
  | [],z => by rw [List.length_nil,Nat.zero_mul]; exact stop false _ _
  | [x],z => by
    rw [insert,plain_cons,show plain w []=[] from rfl,List.append_nil]
    have h := (first false w x [] (num w a) z).trans (stop true _ _)
    rw [plain_cons,show plain w []=[] from rfl,List.append_nil] at h
    exact h.mono
      (by change w+1+1 ≤ 1*(2*w+2)+1; rw [Nat.one_mul];omega)
  | x::y::xs,z => by
    let v := (maskRow (low x w)).reverse++z
    let u := (maskRow (low y w)).reverse++v
    have f := (first false w x (y::xs) (num w a) z).trans (first true w y xs (num w a) v)
    have g := f.trans (base a w (plain w xs) u)
    simp only [insert,plain_cons,List.reverse_append,List.append_assoc]
    exact (g.trans (walk a w xs ((maskRow (low a w)).reverse++u))).mono
      (by simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega)

def price (w l : ℕ) := l*(4*w+4)+2

theorem run (a w : ℕ) (xs : List ℕ) :
    Runs rule (.take false) (bank (plain w xs) (num w a) [] []) .done
      (bank (plain w (insert a xs)) (num w a) [] []) (price w xs.length) := by
  have h := walk a w xs []
  rw [List.append_nil] at h
  have g := rewind [] (num w a) (plain w (insert a xs)).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,plain_len] at g
  refine (h.trans g).mono ?_
  have u := Nat.mul_le_mul_right (w+1) (length a xs)
  unfold price
  ring_nf at u ⊢
  omega

end BitTape.Pick.Pairing
#print axioms BitTape.Pick.Pairing.run
