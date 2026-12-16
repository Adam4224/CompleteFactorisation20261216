module

public import BitTapeKeyCore

@[expose] public section

namespace BitTape.Key
open BitTape.Field (poly word)
open SparseRecoveryCodec (Code PolyTape)
open SparseSupportTranspose (Table)
open Sparse (encode payloads)
open ScaleRun (maskRow)
open BitSparseIndexed (tabulate keyed)
open Pass (vector)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
variable {n k : ℕ}

def segment (w i : ℕ) (p : PolyTape k) :=
  output w ((p.zipIdx i).map (fun z=>(z.2,encode z.1)))

theorem segment_cons (w i : ℕ) (v : Code k) (p : PolyTape k) :
    segment w i (v::p) = ready w (i,encode v) ++ segment w (i+1) p := by
  rw [segment,List.zipIdx_cons,List.map_cons]
  rfl

theorem segment_length (w i : ℕ) (p : PolyTape k) :
    (segment w i p).length = p.length*(w+k+3) := by
  induction p generalizing i with
  | nil => rw [List.length_nil,Nat.zero_mul]; rfl
  | cons v p ih =>
    rw [segment_cons,List.length_append,ready,length_stage,ih,List.length_cons,Nat.succ_mul]
    simp only [Sparse.length_encode]
    omega

theorem segment_vector (w : ℕ) (v : Table n (Code k)) :
    segment w 0 (List.ofFn v.get) = vector w v := by
  unfold segment vector payloads keyed SparseSequentialProducts.coordinates
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

def per (w k : ℕ) := 4*w+k+6

theorem record (w i : ℕ) (v : Code k) (x a b : L) :
    Runs rule start (bank (bits (low i w)) (word v++x) [] [] a b)
      start (bank (bits (low (i+1) w)) x [] [] ((word v).reverse++a)
        ((ready w (i,encode v)).reverse++b)) (per w k) := by
  let q := bits (low i w)
  let z := bits (low (i+1) w)
  let y := Cell.sep::(q++ .mark::b)
  have h : Runs rule start (bank q (word v++x) [] [] a b)
      .take (bank q (word v++x) [] [] a (.mark::b)) 1 := by
    cases e : word v++x with
    | nil => have l := congrArg List.length e; simp at l
    | cons => exact .one rfl (by intro j; cases j <;> rfl)
  have t := take q (word v++x) [] a (.mark::b)
  have e := emit [] (word v++x) q.reverse a (.mark::b)
  rw [List.append_nil] at t
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at e
  have p := payload (encode v) q x a y
  rw [Sparse.length_encode] at p
  have u := bump true (low i w) x [] ((word v).reverse++a) ((word v).reverse++y)
  rw [Zero.bump_low,Bool.toNat_true,List.append_nil] at u
  have r := reset [] x z.reverse ((word v).reverse++a) ((word v).reverse++y)
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at r
  have reo : (ready w (i,encode v)).reverse++b = (word v).reverse++y := by
    simp [ready,stage,pack,digits,high,word,maskRow,bits,List.reverse_append,
      List.append_assoc,y,q]
  rw [reo]
  exact (((((h.trans t).trans e).trans p).trans u).trans r).mono
    (by simp [per,q,z,bits,low]; omega)

theorem walk (w i : ℕ) (p : PolyTape k) (a b : L) :
    Runs rule start (bank (bits (low i w)) (poly p) [] [] a b)
      start (bank (bits (low (i+p.length) w)) [] [] []
        ((poly p).reverse++a) ((segment w i p).reverse++b))
      (p.length*per w k) := by
  induction p generalizing i a b with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    exact .refl _ _
  | cons v p ih =>
    have t := ih (i+1) ((word v).reverse++a) ((ready w (i,encode v)).reverse++b)
    rw [segment_cons,show poly (v::p)=word v++poly p from rfl,List.length_cons,
      show i+(p.length+1)=i+1+p.length by omega]
    simp only [List.reverse_append,List.append_assoc]
    exact ((record w i v (poly p) a b).trans t).mono (by rw [Nat.succ_mul]; omega)

end BitTape.Key
#print axioms BitTape.Key.walk
