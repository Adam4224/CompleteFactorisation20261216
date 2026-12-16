module

public import BitTapePolyShapeCut

@[expose] public section

namespace BitTape.PolyShape
open BitTape.Field (poly word)
open BitTape.Degree (peak tally)
open SparseRecoveryEuclid (trim)
open SparseRecoveryCodec (PolyTape Code isZeroCode)
open SparseSequentialEvaluation (shape)
open Sparse (encode)
open ScaleRun (maskRow)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
variable {k : ℕ}

namespace Cut

theorem zero_code : isZeroCode (0 : Code k) = true := by
  rw [←Degree.encode_zero]
  simp

theorem nonempty (x y : Code k) (p : PolyTape k) :
    Runs rule (.first true) (setup (poly (x::y::p)) [] []) .done
      (setup (poly (x::y::p)) (poly (y::p)) (flag (x::y::p)))
      (2*((p.length+2)*(k+1))+3) := by
  have a := first (encode x) (poly (y::p)) [] true
  have b := second (encode y) (poly p) (word x).reverse [] (isZeroCode x) true
  rw [Degree.encode_zero,Bool.true_and,List.append_nil,Sparse.length_encode] at a b
  have c := rest (poly p) (flag (x::y::p)) (word x).reverse (word y).reverse
  have u : (poly p).reverse ++ (word y).reverse = (poly (y::p)).reverse := by
    rw [show poly (y::p)=word y++poly p from rfl,List.reverse_append]
  rw [u,Field.poly_length] at c
  have d := back [] (flag (x::y::p)) (word x).reverse (poly (y::p)).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,Field.poly_length,List.length_cons] at d
  have e := head (poly (y::p)) (poly (y::p)) (flag (x::y::p)) (word x).reverse
  rw [List.reverse_reverse,List.length_reverse,Field.word_length] at e
  exact ((((a.trans b).trans c).trans d).trans e).mono (by ring_nf;omega)

theorem singleton (x : Code k) :
    Runs rule (.first true) (setup (poly [x]) [] []) .done
      (setup (poly [x]) [] (flag [x])) (2*(k+1)+3) := by
  have a := first (encode x) [] [] true
  rw [Degree.encode_zero,Bool.true_and,List.append_nil,List.append_nil,Sparse.length_encode] at a
  have b : Runs rule (.second (isZeroCode x) true) (bank [] [] [] (word x).reverse [])
      .head (bank [] [] [] (word x).reverse []) 1 :=
    .one rfl (by intro i;cases i <;> rfl)
  have e := head [] [] [] (word x).reverse
  rw [List.reverse_reverse,List.length_reverse,Field.word_length,List.append_nil] at e
  rw [show poly [x] = word x by simp [poly]]
  rw [show flag [x]=[] by simp [flag,shape,zero_code,List.getD]]
  exact ((a.trans b).trans e).mono (by omega)

def price (k n : ℕ) := 2*(n*(k+1))+3

theorem run (p : PolyTape k) :
    Runs rule (.first true) (setup (poly p) [] []) .done
      (setup (poly p) (poly p.tail) (flag p)) (price k p.length) := by
  match p with
  | [] =>
    rw [show flag ([] : PolyTape k)=[] by simp [flag,shape,List.getD]]
    exact (Runs.one rfl (by intro i;cases i <;> rfl)).mono (by simp [price])
  | [x] =>
    rw [price,List.length_singleton,one_mul]
    exact singleton x
  | x::y::p => exact nonempty x y p

end Cut
end BitTape.PolyShape
#print axioms BitTape.PolyShape.Cut.run
