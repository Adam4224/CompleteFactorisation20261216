module

public import BitTapeKeyWalk

@[expose] public section

/-! Restore the sampled scalar stream and erase its indexing template.
No capacity restriction is needed for the low-width representation. -/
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

theorem clear (q a b : L) :
    Runs rule .clear (bank q [] [] [] a b) .restore (bank [] [] [] [] a b) (q.length+1) := by
  induction q with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c q ih =>
    rw [List.length_cons]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans ih).mono (by omega)

theorem restore (x a b : L) :
    Runs rule .restore (bank [] x [] [] a b) .output
      (bank [] (a.reverse++x) [] [] [] b) (a.length+1) := by
  induction a generalizing x with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c a ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::x))).mono (by omega)

theorem send (x y b : L) :
    Runs rule .output (bank [] x y [] [] b) done (setup [] x (b.reverse++y)) (b.length+1) := by
  induction b generalizing y with
  | nil => exact .one rfl (by intro i;cases i <;> rfl)
  | cons c b ih =>
    simp only [List.length_cons,List.reverse_cons,List.append_assoc,List.cons_append]
    exact ((Runs.one rfl (by intro i;cases i <;> rfl)).trans (ih (c::y))).mono (by omega)

def price (w k n : ℕ) := n*(5*w+3*k+10)+w+4

theorem stream (w : ℕ) (p : PolyTape k) :
    Runs rule start (setup (bits (List.replicate w false)) (poly p) [])
      done (setup [] (poly p) (segment w 0 p)) (price w k p.length) := by
  let x := poly p
  let y := segment w 0 p
  let q := bits (low p.length w)
  have h := walk w 0 p [] []
  rw [Zero.low_zero,Nat.zero_add,List.append_nil,List.append_nil] at h
  have t : Runs rule start (bank q [] [] [] x.reverse y.reverse)
      .clear (bank q [] [] [] x.reverse y.reverse) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have g := restore [] x.reverse y.reverse
  have l := send x [] y.reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at g l
  have z := ((((h.trans t).trans (clear q x.reverse y.reverse)).trans g).trans l)
  exact z.mono (by simp only [q,x,y,Field.poly_length,segment_length,bits,List.length_map,
    low,digits_length,per,price];ring_nf;omega)

theorem run (w : ℕ) (v : Table n (Code k)) :
    Runs rule start (setup (bits (List.replicate w false)) (poly (List.ofFn v.get)) [])
      done (setup [] (poly (List.ofFn v.get)) (vector w v)) (price w k n) := by
  simpa only [segment_vector,List.length_ofFn] using stream w (List.ofFn v.get)

theorem run_fn (w : ℕ) (v : Fin n → Code k) :
    Runs rule start (setup (bits (List.replicate w false)) (poly (List.ofFn v)) [])
      done (setup [] (poly (List.ofFn v)) (vector w (tabulate v))) (price w k n) := by
  have h := run w (tabulate v)
  rw [show (tabulate v).get = v from funext (BitSparseIndexed.get_tabulate v)] at h
  exact h

theorem halts (w : ℕ) (v : Table n (Code k)) (p : ℕ) (r : Stream) :
    (compile rule done).Halts r
      (enter start (setup (bits (List.replicate w false)) (poly (List.ofFn v.get)) []) p)
      (enter done (setup [] (poly (List.ofFn v.get)) (vector w v)) p) (2*price w k n) :=
  (run w v).halts stopped p r

end BitTape.Key
#print axioms BitTape.Key.run_fn
#print axioms BitTape.Key.halts
