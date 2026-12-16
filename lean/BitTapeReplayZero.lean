module

public import BitTapeReplayFrame
public import BitTapeReplayCombine
public import BitTapeHalf

@[expose] public section

/-! Copy headers and replace payloads bit by bit with zero. This
uses no preloaded template or external access to the field width. -/
namespace BitTape.Replay
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024

open SparseSupportTranspose (Table)
open SparseRecoveryCodec (Code PolyTape)
open SparseSolverField (Seed)
open SparseBitField (seedWord)
open BitSparseIndexed (combine tabulate replay advance)
open Pass (vector weight)
open Sparse (encode)
variable {m n k w : ℕ}

def zero (m k : ℕ) : Table m (Code k) := tabulate (fun _=>0)

namespace Frame
open ScaleRun (badge ready_eq maskRow mask_cons)

theorem read_header (u : List Bool) (x a b : L) :
    Runs rule .header (bank (bits u ++ .sep::x) [] a b)
      .payload (bank x [] (.sep::((bits u).reverse++a)) (.sep::((bits u).reverse++b)))
      (u.length+1) := by
  induction u generalizing a b with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d u ih =>
    have h := ih (.bit d::a) (.bit d::b)
    simp only [bits,List.map_cons,List.reverse_cons,List.cons_append,List.append_assoc,List.length_cons]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem read_data (u : List Bool) (x a b : L) :
    Runs rule .payload (bank (maskRow u++x) [] a b)
      .header (bank x [] ((maskRow u).reverse++a)
        ((maskRow (List.replicate u.length false)).reverse++b)) (u.length+1) := by
  induction u generalizing a b with
  | nil => exact .one rfl (by intro i; cases i <;> rfl)
  | cons d u ih =>
    have h := ih (.bit d::a) (.bit false::b)
    simp only [mask_cons,List.length_cons,List.replicate_succ,List.reverse_cons,List.cons_append,
      List.append_assoc]
    exact ((Runs.one rfl (by intro i; cases i <;> rfl)).trans h).mono (by omega)

theorem read_row (w i : ℕ) (u : Code k) (x a b : L) :
    Runs rule .header (bank (ready w (i,encode u)++x) [] a b)
      .header (bank x [] ((ready w (i,encode u)).reverse++a)
        ((ready w (i,encode (0 : Code k))).reverse++b)) (w+k+3) := by
  let q := bits (high i w)
  let tail := maskRow (encode u)++x
  have p : Runs rule .header (bank (ready w (i,encode u)++x) [] a b)
      .header (bank (q ++ .sep::tail) [] (.mark::a) (.mark::b)) 1 := by
    simp only [ready_eq,badge,List.cons_append,List.append_assoc]
    exact .one rfl (by intro c; cases c <;> rfl)
  have h := read_header (high i w) tail (.mark::a) (.mark::b)
  have z := read_data (encode u) x (.sep::(q.reverse++ .mark::a)) (.sep::(q.reverse++ .mark::b))
  have t := (p.trans h).trans z
  have len : 1+((high i w).length+1)+((encode u).length+1)≤w+k+3 := by
    simp only [high,low,List.length_reverse,digits_length,Sparse.length_encode]
    omega
  simpa [ready_eq,badge,q,List.reverse_append] using t.mono len

theorem read_rows (w : ℕ) (is : List (Fin m)) (x : Table m (Code k)) (a b : L) :
    Runs rule .header (bank (rows w is x) [] a b)
      .rewind (bank [] [] ((rows w is x).reverse++a) ((rows w is (zero m k)).reverse++b))
      (is.length*(w+k+3)+1) := by
  induction is generalizing a b with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .one rfl (by intro c; cases c <;> rfl)
  | cons i is ih =>
    have p := read_row w i.val (x.get i) (rows w is x) a b
    have n := ih ((ready w (i.val,encode (x.get i))).reverse++a)
      ((ready w (i.val,encode (0 : Code k))).reverse++b)
    simp only [rows_cons,List.reverse_append,List.append_assoc,zero,BitSparseIndexed.get_tabulate]
    exact (p.trans n).mono (by rw [List.length_cons,Nat.succ_mul is.length]; omega)

theorem initial (w : ℕ) (x : Table m (Code k)) :
    Runs rule .header (setup (vector w x) [])
      .done (setup (vector w x) (vector w (zero m k))) (2*(m*(w+k+3))+2) := by
  have p := read_rows w (List.finRange m) x [] []
  simp only [rows_full,List.append_nil,List.length_finRange] at p
  have len : (vector w x).reverse.length=(vector w (zero m k)).reverse.length := by
    rw [List.length_reverse,List.length_reverse,Half.vector_size,Half.vector_size]
  have t := p.trans (rewind len [] [])
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse,Half.vector_size] at t
  exact t.mono (by omega)

end Frame
end BitTape.Replay
#print axioms BitTape.Replay.Frame.initial
