module

public import BitSparsePaidKrylov
public import BitSparsePaidScan

@[expose] public section

/-! Astra 6.2. Explicit early-exit tests and binary sparse validation on the
same marked coordinate as the mounted solver. -/
namespace BitSparsePaidValidation
open BitSparsePaidFold
open BitSparseCorePrice (Packed Vector)
open BitSparseIndexed (tabulate keyed)
open SparseSupportTranspose (Table)
set_option autoImplicit false
set_option maxHeartbeats 2500000

def all {α : Type} {f : α→Bool} {k : ℕ} (body : (x : α)→Paid (f x) k) (xs : List α) :
    Paid (xs.all f) (xs.length*(k+3)+1) :=
  match xs with
  | [] => by simpa only [List.all_nil,List.length_nil,zero_mul,zero_add] using charge true 1
  | x::tail => by
    let p := body x
    have hp := p.fits
    match h : p.value with
    | false =>
      refine ⟨false,p.work+3,?_,?_⟩
      · simp only [List.all_cons,←p.agrees,h,Bool.false_and]
      · rw [List.length_cons,Nat.succ_mul]; nlinarith only [hp,Nat.zero_le (tail.length*(k+3))]
    | true =>
      let r := all body tail
      refine ⟨r.value,p.work+r.work+3,?_,?_⟩
      · simp only [List.all_cons,←p.agrees,h,Bool.true_and,r.agrees]
      · have hr := r.fits
        rw [List.length_cons,Nat.succ_mul]; omega

def find {α : Type} {f : α→Bool} {k : ℕ} (body : (x : α)→Paid (f x) k) (xs : List α) :
    Paid (xs.find? f) (xs.length*(k+3)+1) :=
  match xs with
  | [] => by simpa using charge (none : Option α) 1
  | x::tail => by
    let p := body x
    have hp := p.fits
    match h : p.value with
    | true =>
      refine ⟨some x,p.work+3,?_,?_⟩
      · simp [List.find?,←p.agrees,h]
      · rw [List.length_cons,Nat.succ_mul]; nlinarith only [hp,Nat.zero_le (tail.length*(k+3))]
    | false =>
      let r := find body tail
      refine ⟨r.value,p.work+r.work+3,?_,?_⟩
      · simpa [List.find?,←p.agrees,h] using r.agrees
      · have hr := r.fits; rw [List.length_cons,Nat.succ_mul]; omega

def binRow {m : ℕ} (v : Table m (ZMod 2)) (xs : List (Fin m)) :
    Paid (BitSparseIndexed.row v xs).1 (6*xs.length+1) :=
  match xs with
  | [] => by simpa [BitSparseIndexed.row] using charge (0 : ZMod 2) 1
  | i::tail => by
    let r := binRow v tail
    refine ⟨v.get i+r.value,r.work+6,congrArg (v.get i+·) r.agrees,?_⟩
    have hr := r.fits; simp only [List.length_cons,Nat.succ_eq_add_one]; omega

def binMatrix {c m : ℕ} (bw : Table c (List (Fin m))) (v : Table m (ZMod 2)) :
    Paid (BitSparseIndexed.multiply bw v).1 ((SparseSequentialProducts.edges bw.get).length*6+c+4*c) := by
  let p := tab fun i=>binRow v (bw.get i)
  apply widen (castValue p (by simp [BitSparseIndexed.multiply]))
  have eqn := BitSparsePaidVector.sum_affine (List.finRange c) (fun i=>(bw.get i).length) 6 1
  simpa only [SparseSequentialProducts.edges_length,List.length_finRange,Nat.mul_one,
    Nat.mul_comm 6] using Nat.add_le_add_right eqn.le (4*c)

theorem allMap {α β : Type} (xs : List α) (f : α→β) (g : β→Bool) :
    (xs.map f).all g=xs.all (fun x=>g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.all_cons,ih]

def fieldZero {c w : ℕ} (v : Vector c w) :
    Paid (SparseSequentialTrial.zeroField (keyed (BitSparseCorePrice.decodeVector v)))
      (c*(8*(w+1)+3)+1) := by
  let p := all (fun i=>BitSparsePaidScan.zero (v.get i)) (List.finRange c)
  have same : (List.finRange c).all (fun i=>SparseRecoveryCodec.isZeroCode (BitSparseCorePrice.unpack (v.get i)))=
      SparseSequentialTrial.zeroField (keyed (BitSparseCorePrice.decodeVector v)) := by
    simp only [SparseSequentialTrial.zeroField,keyed,SparseSequentialProducts.coordinates,
      allMap,BitSparseCorePrice.decode_get]
  exact widen (castValue p same) (by simp)

def binZero {c : ℕ} (v : Table c (ZMod 2)) :
    Paid (SparseSequentialTrial.zeroBinary (keyed v)) (c*(2+3)+1) := by
  let p := all (fun i=>charge (decide (v.get i=0)) 2) (List.finRange c)
  have same : (List.finRange c).all (fun i=>decide (v.get i=0))=SparseSequentialTrial.zeroBinary (keyed v) := by
    simp only [SparseSequentialTrial.zeroBinary,keyed,SparseSequentialProducts.coordinates,allMap]
  exact widen (castValue p same) (by simp)

end BitSparsePaidValidation
set_option linter.hashCommand false in
#print axioms BitSparsePaidValidation.fieldZero
set_option linter.hashCommand false in
#print axioms BitSparsePaidValidation.binMatrix
