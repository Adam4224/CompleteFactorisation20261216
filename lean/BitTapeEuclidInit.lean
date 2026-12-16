module

public import BitTapeEuclidInitRead

@[expose] public section

namespace BitTape.Euclid.Init
open BitTape.Sparse (encode)
open BitTape.Field (word poly)
open SparseRecoveryCodec (Code PolyTape oneCode shift)
open BitTape.ScaleRun (maskRow)
open BitTape.Degree (tally)
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
variable {k : ℕ}

def padding (k n : ℕ) := poly (List.replicate n (0 : Code k))

theorem pad_pair (k m : ℕ) :
    padding k (2*(m+1)) = padding k (2*m) ++ word (0 : Code k) ++ word (0 : Code k) := by
  rw [Nat.mul_succ]
  simp [padding,poly,List.replicate_succ']

theorem walk (m : ℕ) (vs : PolyTape k) (len : vs.length=2*m) (x y b t : L) :
    Run (.ready false) (bank (poly vs) x y b t []) .done
      (bank [] (padding k (2*m) ++ x) (poly vs.reverse ++ y) b (tally m ++ t) [])
      (m*(4*k+8)+1) := by
  induction m generalizing vs x y t with
  | zero =>
    simp only [Nat.mul_zero,List.length_eq_zero_iff] at len
    subst vs
    rw [Nat.zero_mul]
    exact Runs.one rfl (by intro i; cases i <;> rfl)
  | succ m ih =>
    match vs with
    | [] => simp at len
    | [_] => simp at len; omega
    | a::c::vs =>
      have l : vs.length = 2*m := by simp only [List.length_cons] at len; omega
      have h := take_one false a (word c ++ poly vs) x y b t
      have g := take_one true c (poly vs) (word (0 : Code k) ++ x) (word a ++ y) b t
      have r := (h.trans g).trans (ih vs l _ _ _)
      rw [pad_pair,List.reverse_cons,List.reverse_cons,Nat.succ_mul m]
      have e : tally (m+1) = tally m ++ [.mark] := List.replicate_succ'
      rw [e]
      simp only [poly,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
        List.append_assoc,List.singleton_append,ite_true] at r ⊢
      apply r.mono; omega

theorem seed (kp : 0<k) (v : Code k) (s : L) :
    let u := word (oneCode k)
    Run .start (bank (word v ++ s) [] [] [] [] []) (.ready false)
      (bank (word v ++ s) u [] u [] []) (2*k+3) := by
  intro u
  cases k with
  | zero => omega
  | succ k =>
    have l := Sparse.length_encode v
    unfold u word
    rw [←show word (oneCode (k+1))=maskRow (encode (oneCode (k+1))) from rfl,unit_word]
    cases h : encode v with
    | nil => simp [h] at l
    | cons d xs =>
      simp [h] at l
      have a := units d xs s
      dsimp only at a
      rw [l] at a
      exact a.mono (by omega)

def price (k m : ℕ) := 2*k+3+(m*(4*k+8)+1)

theorem run (kp : 0<k) (m : ℕ) (mp : 0<m) (vs : PolyTape k) (len : vs.length=2*m) :
    Run .start (bank (poly vs) [] [] [] [] []) .done
      (bank [] (poly (shift (2*m) [oneCode k])) (poly vs.reverse) (poly [oneCode k]) (tally m) [])
      (price k m) := by
  have a := walk m vs len (word (oneCode k)) [] (word (oneCode k)) []
  rw [List.append_nil,List.append_nil] at a
  have b : Run .start (bank (poly vs) [] [] [] [] []) (.ready false)
      (bank (poly vs) (word (oneCode k)) [] (word (oneCode k)) [] []) (2*k+3) := by
    cases vs with
    | nil => simp at len; omega
    | cons v vs => exact seed kp v (poly vs)
  simpa only [padding,shift,poly,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,price] using b.trans a

end BitTape.Euclid.Init
#print axioms BitTape.Euclid.Init.run
