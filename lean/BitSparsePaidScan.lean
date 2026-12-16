module

public import BitSparsePaidPoly

@[expose] public section

/-! Astra 6.2. Costed list primitives used in packed Euclidean recovery.
The test for a zero word uses the computed length of the actual bit scan. -/
namespace BitSparsePaidScan
open BitSparsePaidFold
open BitSparsePaidPoly (unit basic)
open BitSparseCorePrice (Packed)
open BitSparseCorePrice.Recovery (Tape)
set_option autoImplicit false
set_option maxHeartbeats 1200000

def take {α : Type} (i : ℕ) (xs : List α) : Paid (xs.take i) (3*(xs.length+1)) :=
  match i,xs with
  | 0,_ => widen (charge [] 1) (by omega)
  | _+1,[] => widen (charge [] 1) (by simp)
  | k+1,x::tail => by
    let p := take k tail
    exact ⟨x::p.value,p.work+3,congrArg (List.cons x) p.agrees,
      by have h := p.fits; simp only [List.length_cons,Nat.succ_eq_add_one]; omega⟩

def get {α : Type} (i : ℕ) (xs : List α) (fallback : α) :
    Paid (xs.getD i fallback) (2*(xs.length+1)) :=
  match i,xs with
  | _,[] => widen (charge fallback 1) (by simp)
  | 0,x::tail => widen (charge x 2) (by omega)
  | k+1,_::tail => by
    let p := get k tail fallback
    exact ⟨p.value,p.work+2,p.agrees,
      by have h := p.fits; simp only [List.length_cons,Nat.succ_eq_add_one]; omega⟩

def append {α : Type} (xs ys : List α) : Paid (xs++ys) (3*(xs.length+1)) :=
  match xs with
  | [] => widen (charge ys 1) (by simp)
  | x::tail => by
    let p := append tail ys
    exact ⟨x::p.value,p.work+3,congrArg (List.cons x) p.agrees,
      by have h := p.fits; simp only [List.length_cons,Nat.succ_eq_add_one]; omega⟩

def zero {w : ℕ} (a : Packed w) :
    Paid (SparseRecoveryCodec.isZeroCode (BitSparseCorePrice.unpack a)) (8*(w+1)) := by
  let bits := SparseBitField.ofBlock (BitSparseCorePrice.unpack a)
  let p := BitSparseScalarSlotTrace.isZeroRun bits
  refine ⟨p.1,p.2+4*(w+1),BitSparseScalarSlotTrace.is_zero_value _,?_⟩
  have h := BitSparseScalarSlotTrace.is_zero_slots bits
  have len : bits.length=w := by simp [bits,SparseBitField.ofBlock]
  change (BitSparseScalarSlotTrace.isZeroRun bits).2+_≤_
  omega

def degree {w : ℕ} (a : Tape w) :
    Paid (BitSparseCorePrice.Recovery.degree? a) ((a.length+1)*unit w) :=
  match a with
  | [] => widen (charge none 1) (by have h := (basic w).1; simpa using (show 1≤unit w by omega))
  | x::xs => by
    let r := degree xs
    have hr := r.fits
    have hu := (basic w).1
    match eq : r.value with
    | some d =>
      refine ⟨some (d+1),r.work+3,?_,?_⟩
      · rw [BitSparseCorePrice.Recovery.degree?,←r.agrees,eq]
      · simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hr ⊢; omega
    | none =>
      let q := zero x
      refine ⟨if q.value then none else some 0,r.work+q.work+3,?_,?_⟩
      · rw [BitSparseCorePrice.Recovery.degree?,←r.agrees,eq,q.agrees]
      · have hq := q.fits
        simp only [List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul] at hr ⊢; omega

def trim {w : ℕ} (a : Tape w) :
    Paid (BitSparseCorePrice.Recovery.trim a) (2*(a.length+1)*unit w) := by
  let p := degree a
  have hp := p.fits
  have hu : 3≤unit w := by have h := (basic w).1; omega
  have copy := Nat.mul_le_mul_right (a.length+1) hu
  match eq : p.value with
  | none =>
    refine ⟨[],p.work+1,?_,?_⟩
    · rw [BitSparseCorePrice.Recovery.trim,←p.agrees,eq]
    · nlinarith only [hp,copy]
  | some d =>
    let q := take (d+1) a
    refine ⟨q.value,p.work+q.work,?_,?_⟩
    · rw [BitSparseCorePrice.Recovery.trim,←p.agrees,eq]; exact q.agrees
    · nlinarith only [hp,q.fits,copy]

end BitSparsePaidScan
set_option linter.hashCommand false in
#print axioms BitSparsePaidScan.trim
