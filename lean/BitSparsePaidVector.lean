module

public import BitSparsePaidFold

@[expose] public section

/-! Astra 6.2. Costed traversals of the two orientations of the mounted
sparse support. An entry is visited once for each occurrence, including
repetitions. The scale operations use the operand-dependent scalar clock. -/
namespace BitSparsePaidVector
open BitSparsePaidFold
open BitSparseCorePrice (Packed Vector)
open SparseBitPolynomial (Word)
open SparseSupportTranspose (Table)
open BitSparseIndexed (get_tabulate tabulate)
set_option autoImplicit false
set_option maxHeartbeats 2000000

def overhead {α : Type} {x : α} {b : ℕ} (p : Paid x b) (k : ℕ) : Paid x (b+k) :=
  ⟨p.value,p.work+k,p.agrees,Nat.add_le_add_right p.fits k⟩

theorem sum_affine {α : Type} (xs : List α) (f : α→ℕ) (k h : ℕ) :
    (xs.map (fun i=>f i*k+h)).sum=(xs.map f).sum*k+xs.length*h := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_eq_add_one,ih]; ring

def row {n w : ℕ} (v : Vector n w) (coords : List (Fin n)) :
    Paid (BitSparseCorePrice.row v coords).1 (coords.length*(8*(w+1)+3)+(w+1)) :=
  match coords with
  | [] => by simpa only [List.length_nil,zero_mul,zero_add,BitSparseCorePrice.row] using
      (charge (BitSparseCorePrice.pack (w:=w) 0) (w+1))
  | i::tail => by
    let p := next (row v tail) (fun z=>overhead (plus (v.get i) z) 3)
    exact widen p (by simp only [List.length_cons,Nat.succ_mul]; omega)

def matrix {m n w : ℕ} (support : Table m (List (Fin n))) (v : Vector n w) :
    Paid (BitSparseCorePrice.applyMatrix support v).1
      ((SparseSequentialProducts.edges support.get).length*(8*(w+1)+3)+m*(w+1)+4*m) := by
  let p := tab fun i=>row v (support.get i)
  apply widen (castValue p (by simp [BitSparseCorePrice.applyMatrix]))
  rw [sum_affine,SparseSequentialProducts.edges_length]
  simp

def diag {n w : ℕ} (f : Word) (hf : f.length≤w+1) (a b : Vector n w) :
    Paid (BitSparseCorePrice.diagonal f a b) (n*(50*(w+1)^2+2)+4*n) := by
  let p := tab fun i=>overhead (mul f hf (a.get i) (b.get i)) 2
  apply widen p
  simp

def advance {m c w : ℕ} (f : Word) (hf : f.length≤w+1)
    (fw : Table m (List (Fin c))) (bw : Table c (List (Fin m)))
    (d : Vector m w) (e : Vector c w) (x : Vector m w) :
    Paid (BitSparseCorePrice.advance f fw bw d e x).1
      (((SparseSequentialProducts.edges fw.get).length+
        (SparseSequentialProducts.edges bw.get).length)*(8*(w+1)+3)+
        (m+c)*(w+1+4+50*(w+1)^2+2+4)) := by
  let p := next (matrix bw x) fun a=>next (diag f hf e a) fun b=>
    next (matrix fw b) fun z=>diag f hf d z
  apply widen p
  exact le_of_eq (by ring)

end BitSparsePaidVector
set_option linter.hashCommand false in
#print axioms BitSparsePaidVector.advance
